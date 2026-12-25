import NoThreeInLine.Closure.ConcreteGloRSOscBase

/-!
# Concrete `I_glo` Coordinate-1 & Coordinate-2 `L¹` Micro-Cell Oscillation (`ConcreteGloRSOsc`)

Proves ALL SIX discrete Band-3 `L¹` micro-cell oscillation & sine-cancellation bounds required by
`ConcreteGloRSTail`, with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms**:

1. **Sliver-Free Full-Square `H = D + 2` Representation & Annulus Counting**
   (`microSubCellPts_eq_fullSquare_linearBands`, `band3_q_annulus_sum_le`):
   - Represents EVERY `microSubCellPts B₃` (even 1-point boundary slivers!) inside its full
     micro-square `[u₀, u₀ + L₁) × [v₀, v₀ + L₂)` (`n / m ≤ L₁, L₂ ≤ n / m + 1`, `n / L + 1 ≤ 2 m`)
     intersected with `H = D + 2` linear bands, completely eliminating boundary-sliver blowup in
     `mobius_large_div_tail_le`.
2. **Exact Coupled `(k₁, k₃)` Parametrization & `∂C₁` Interior/Collar Partition**
   (`egloPairSet`, `egloPZ_diff_le`, `eglo_triple_fiber_eq_interior`,
   `eglo_triple_noninterior_mem_collar`, `eglo_mobius_pairSet_sum_le`):
   - Uses the exact coupled range `1 ≤ k₃ ≤ n / RB2`, `1 ≤ |k₁| ≤ k₃ * (n / R_disk + 1)` so EVERY
     Möbius subterm stays strictly `o(egloRScale n m)`!
3. **Finite-`n` Unweighted `L¹` Micro-Cell Oscillation (`egloT2_L1_osc_le`, `egloT1_L1_osc_le`)**.
4. **Finite-`n` Character `L¹` Micro-Cell Oscillation & Sine Cancellation
   (`egloT2Hat_L1_osc_le`, `egloT1Hat_L1_osc_le`, `egloT2Sin_L1_le`, `egloT1Sin_L1_le`)**.
5. **Asymptotic Quantitative Bound (`exists_N_eglo_rs_osc_small`)**:
   - At `m = egloMicroGridM p n`, `RB2 ≈ n^{η₁}`, choosing `R_disk = ⌊n^{1 - 0.06 η₁}⌋`,
     `R_2 = ⌊n^{1 - 0.50 η₁}⌋`, `D_cut = ⌊n^{η₁ / 6}⌋`, ALL SIX `L¹` oscillation/sine errors are
     `≤ ε * egloRScale n m` uniformly over all `c₁, c₂, B₃, a, isIm` for all `n ≥ N_osc`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Geometry Helpers, Full-Square `H = D + 2` Bands & `q`-Annulus Bound -/

lemma rInfVec_neg (a b : ℤ) : rInfVec (-a, -b) = rInfVec (a, b) := by
  unfold rInfVec; simp only [Int.natAbs_neg]

lemma gcdVec_neg (a b : ℤ) : gcdVec (-a, -b) = gcdVec (a, b) := by
  unfold gcdVec; simp only [Int.natAbs_neg]

lemma rInfVec_primVec_neg (a b : ℤ) :
    rInfVec (primVec (-a, -b)) = rInfVec (primVec (a, b)) := by
  by_cases hd : (a, b) = (0, 0)
  · rcases Prod.ext_iff.mp hd with ⟨rfl, rfl⟩; simp [primVec, rInfVec]
  · have hgPos : 0 < gcdVec (a, b) := gcdVec_pos_of_ne_zero hd
    have hMul1 : gcdVec (a, b) * rInfVec (primVec (a, b)) = rInfVec (a, b) := by
      conv_rhs => rw [← mul_primVec_eq (a, b)]
      unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    have hMul2 : gcdVec (-a, -b) * rInfVec (primVec (-a, -b)) = rInfVec (-a, -b) := by
      conv_rhs => rw [← mul_primVec_eq (-a, -b)]
      unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    rw [gcdVec_neg, rInfVec_neg] at hMul2
    exact Nat.eq_of_mul_eq_mul_left hgPos (hMul2.trans hMul1.symm)

lemma rInfVec_primVec_p_sub_v_eq_v_sub_w {n : ℕ} {v p w : Fin n × Fin n}
    (hvp : v ≠ p) (hvw : v ≠ w) (hCol : Collinear (toZ v) (toZ p) (toZ w)) :
    rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) =
      rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) := by
  have h1 := rInfVec_primVec_eq_of_collinear hvp hvw hCol
  have hNeg : ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) =
      (-((v.1.1 : ℤ) - (w.1.1 : ℤ)), -((v.2.1 : ℤ) - (w.2.1 : ℤ))) :=
    Prod.ext (by ring) (by ring)
  rw [h1, hNeg, rInfVec_primVec_neg]

/-- **Sliver-Free Full-Square `H = D + 2` Linear-Band Representation of `microSubCellPts`**:
    Uses the FULL micro-square box `[u₀, u₀ + L₁) × [v₀, v₀ + L₂)` (so `n / m ≤ L₁, L₂ ≤ n / m + 1`,
    `1 ≤ max L₁ L₂`, and `n / max L₁ L₂ + 1 ≤ 2 * m` for EVERY `B`, even 1-point slivers!),
    intersected with `D + 2` `LinearBand`s (the `D` Band-1 bands plus the 2 axis-aligned bands
    of `B.cell`'s macro rectangle). -/
theorem microSubCellPts_eq_fullSquare_linearBands {n R0 M_dir m : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hm : 0 < m) (hmn : m ≤ n) (B : MicroSubCell R0 m) :
    ∃ (u₀ v₀ L₁ L₂ : ℕ) (bands : Fin (Fintype.card (PaperBand1DirIdx R0) + 2) → LinearBand),
      u₀ + L₁ ≤ n ∧ v₀ + L₂ ≤ n ∧
      n / m ≤ L₁ ∧ L₁ ≤ n / m + 1 ∧
      n / m ≤ L₂ ∧ L₂ ≤ n / m + 1 ∧
      1 ≤ max L₁ L₂ ∧ n / max L₁ L₂ + 1 ≤ 2 * m ∧
      ∀ p : Fin n × Fin n,
        p ∈ microSubCellPts hn R0 M_dir hm B ↔
          u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
          ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)) := by
  have hSq := microSquarePts_eq_rect hn hm B.ix B.iy
  dsimp only at hSq
  rcases hSq with ⟨huN, hvN, hL1Lo, hL1Hi, hL2Lo, hL2Hi, hSqEq, _⟩
  set u₀ : ℕ := (B.ix.1 * n + m - 1) / m
  set L₁ : ℕ := ((B.ix.1 + 1) * n + m - 1) / m - u₀
  set v₀ : ℕ := (B.iy.1 * n + m - 1) / m
  set L₂ : ℕ := ((B.iy.1 + 1) * n + m - 1) / m - v₀
  obtain ⟨a, b, c0, d0, bands0, _, _, hCellIff⟩ := paperRefinedCellPts_eq_linearBands hn hM B.cell
  let D := Fintype.card (PaperBand1DirIdx R0)
  let bandX : LinearBand := ⟨1, 0, (a : ℤ), (b : ℤ), Or.inl one_ne_zero⟩
  let bandY : LinearBand := ⟨0, 1, (c0 : ℤ), (d0 : ℤ), Or.inr one_ne_zero⟩
  let bands : Fin (D + 2) → LinearBand := fun i =>
    if h1 : i.1 < D then bands0 ⟨i.1, h1⟩
    else if i.1 = D then bandX
    else bandY
  have hnmPos : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hMaxLo : n / m ≤ max L₁ L₂ := le_trans hL1Lo (le_max_left L₁ L₂)
  have hMaxPos : 1 ≤ max L₁ L₂ := le_trans hnmPos hMaxLo
  have hDivLe : n / max L₁ L₂ + 1 ≤ 2 * m := by
    have h1 : n / max L₁ L₂ ≤ n / (n / m) := Nat.div_le_div_left hMaxLo hnmPos
    have h2 : n < (n / m) * (2 * m) := by
      have hdm := Nat.div_add_mod n m
      have hrm := Nat.mod_lt n hm
      have hMul : m * (n / m) + m ≤ (n / m) * (2 * m) := by nlinarith
      omega
    have h3 : n / (n / m) < 2 * m := (Nat.div_lt_iff_lt_mul hnmPos).mpr (by rw [mul_comm]; exact h2)
    omega
  refine ⟨u₀, v₀, L₁, L₂, bands, huN, hvN, hL1Lo, hL1Hi, hL2Lo, hL2Hi, hMaxPos, hDivLe, fun p => ?_⟩
  rw [mem_microSubCellPts_iff, hCellIff p,
      show microSquareOfPt hn hm p = (B.ix, B.iy) ↔ p ∈ microSquarePts hn hm B.ix B.iy by simp [microSquarePts],
      hSqEq, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hB0⟩, hu1, hu2, hv1, hv2⟩
    refine ⟨hu1, hu2, hv1, hv2, fun i => ?_⟩
    dsimp only [bands]
    split_ifs with h1 h2
    · exact hB0 ⟨i.1, h1⟩
    · simp only [bandX, LinearBand.memZ, one_mul, zero_mul, add_zero]; exact ⟨by omega, by omega⟩
    · simp only [bandY, LinearBand.memZ, one_mul, zero_mul, zero_add]; exact ⟨by omega, by omega⟩
  · rintro ⟨hu1, hu2, hv1, hv2, hAll⟩
    have hX := hAll ⟨D, by omega⟩
    have hY := hAll ⟨D + 1, by omega⟩
    dsimp only [bands] at hX hY
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, bandX, LinearBand.memZ, one_mul, zero_mul, add_zero] at hX
    have hD1NotLt : ¬ (D + 1 < D) := by omega
    have hD1Ne : D + 1 ≠ D := by omega
    simp only [hD1NotLt, hD1Ne, ↓reduceDIte, ↓reduceIte, bandY, LinearBand.memZ, one_mul, zero_mul, zero_add] at hY
    refine ⟨⟨by omega, by omega, by omega, by omega, fun j => ?_⟩, hu1, hu2, hv1, hv2⟩
    have hj := hAll ⟨j.1, by omega⟩
    dsimp only [bands, D] at hj
    simp only [j.2, ↓reduceDIte] at hj
    exact hj

/-- `L_∞` triangle bound for `rInfVec`: if `|x - x₀| ≤ δ` and `|y - y₀| ≤ δ`, then
    `|rInfVec (x, y) - rInfVec (x₀, y₀)| ≤ δ`. -/
lemma abs_rInfVec_sub_le {x y x₀ y₀ : ℤ} {δ : ℕ}
    (hx : |x - x₀| ≤ (δ : ℤ)) (hy : |y - y₀| ≤ (δ : ℤ)) :
    |(rInfVec (x, y) : ℤ) - (rInfVec (x₀, y₀) : ℤ)| ≤ (δ : ℤ) := by
  unfold rInfVec
  have hax : |(x.natAbs : ℤ) - (x₀.natAbs : ℤ)| ≤ (δ : ℤ) := by
    rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs]
    exact le_trans (abs_abs_sub_abs_le_abs_sub x x₀) hx
  have hay : |(y.natAbs : ℤ) - (y₀.natAbs : ℤ)| ≤ (δ : ℤ) := by
    rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs]
    exact le_trans (abs_abs_sub_abs_le_abs_sub y y₀) hy
  have h1 : ((max x.natAbs y.natAbs : ℕ) : ℤ) = max (x.natAbs : ℤ) (y.natAbs : ℤ) := Nat.cast_max _ _
  have h2 : ((max x₀.natAbs y₀.natAbs : ℕ) : ℤ) = max (x₀.natAbs : ℤ) (y₀.natAbs : ℤ) := Nat.cast_max _ _
  rw [h1, h2]
  have hx1 := (abs_le.mp hax).1; have hx2 := (abs_le.mp hax).2
  have hy1 := (abs_le.mp hay).1; have hy2 := (abs_le.mp hay).2
  have hL1 : (x₀.natAbs : ℤ) ≤ (x.natAbs : ℤ) + (δ : ℤ) := by linarith
  have hL2 : (y₀.natAbs : ℤ) ≤ (y.natAbs : ℤ) + (δ : ℤ) := by linarith
  have hR1 : (x.natAbs : ℤ) ≤ (x₀.natAbs : ℤ) + (δ : ℤ) := by linarith
  have hR2 : (y.natAbs : ℤ) ≤ (y₀.natAbs : ℤ) + (δ : ℤ) := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : max (x₀.natAbs : ℤ) (y₀.natAbs : ℤ) ≤ max (x.natAbs : ℤ) (y.natAbs : ℤ) + (δ : ℤ) :=
      max_le (le_trans hL1 (add_le_add (le_max_left _ _) le_rfl))
             (le_trans hL2 (add_le_add (le_max_right _ _) le_rfl))
    linarith
  · have : max (x.natAbs : ℤ) (y.natAbs : ℤ) ≤ max (x₀.natAbs : ℤ) (y₀.natAbs : ℤ) + (δ : ℤ) :=
      max_le (le_trans hR1 (add_le_add (le_max_left _ _) le_rfl))
             (le_trans hR2 (add_le_add (le_max_right _ _) le_rfl))
    linarith

lemma rInfVec_diff_micro_le {n R0 M_dir m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {B₂ B₃ : MicroSubCell R0 m} {w w₀ v v₀ : Fin n × Fin n}
    (hw : w ∈ microSubCellPts hn R0 M_dir hm B₂) (hw₀ : w₀ ∈ microSubCellPts hn R0 M_dir hm B₂)
    (hv : v ∈ microSubCellPts hn R0 M_dir hm B₃) (hv₀ : v₀ ∈ microSubCellPts hn R0 M_dir hm B₃) :
    |(rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ) -
      (rInfVec ((v₀.1.1 : ℤ) - (w₀.1.1 : ℤ), (v₀.2.1 : ℤ) - (w₀.2.1 : ℤ)) : ℤ)| ≤
      ((2 * (n / m + 1) : ℕ) : ℤ) := by
  have hdw := microSubCellPts_coord_diff_le hn R0 M_dir hm B₂ hw hw₀
  have hdv := microSubCellPts_coord_diff_le hn R0 M_dir hm B₃ hv hv₀
  have hx : |((v.1.1 : ℤ) - (w.1.1 : ℤ)) - ((v₀.1.1 : ℤ) - (w₀.1.1 : ℤ))| ≤ ((2 * (n / m + 1) : ℕ) : ℤ) := by
    have hEq : ((v.1.1 : ℤ) - (w.1.1 : ℤ)) - ((v₀.1.1 : ℤ) - (w₀.1.1 : ℤ)) =
        ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)) + (-((w.1.1 : ℤ) - (w₀.1.1 : ℤ))) := by ring
    rw [hEq]
    have hTri := abs_add_le ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)) (-((w.1.1 : ℤ) - (w₀.1.1 : ℤ)))
    rw [abs_neg] at hTri
    push_cast; linarith [hdv.1, hdw.1]
  have hy : |((v.2.1 : ℤ) - (w.2.1 : ℤ)) - ((v₀.2.1 : ℤ) - (w₀.2.1 : ℤ))| ≤ ((2 * (n / m + 1) : ℕ) : ℤ) := by
    have hEq : ((v.2.1 : ℤ) - (w.2.1 : ℤ)) - ((v₀.2.1 : ℤ) - (w₀.2.1 : ℤ)) =
        ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)) + (-((w.2.1 : ℤ) - (w₀.2.1 : ℤ))) := by ring
    rw [hEq]
    have hTri := abs_add_le ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)) (-((w.2.1 : ℤ) - (w₀.2.1 : ℤ)))
    rw [abs_neg] at hTri
    push_cast; linarith [hdv.2, hdw.2]
  exact abs_rInfVec_sub_le hx hy

/-- **Piece 2 (`q`-Annulus Bound)**:
    Total number of collinear triples `(p, w, v) ∈ univ × univ × B₃` whose primitive direction
    `e = primVec (v - w)` lies in the annulus `R_lo ≤ rInfVec e ≤ R_hi` (`1 ≤ R_lo`, `R_hi ≤ n`)
    is `≤ 72 * |B₃| * n² * (Icc R_lo R_hi).card / R_lo`! -/
theorem band3_q_annulus_sum_le {n R_lo R_hi : ℕ} (hLo : 1 ≤ R_lo) (hHi : R_hi ≤ n)
    (B₃ : Finset (Fin n × Fin n)) :
    (∑ v ∈ B₃,
      (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        R_lo ≤ rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ≤ R_hi).card : ℝ)) ≤
      72 * (B₃.card : ℝ) * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ)) := by
  have hLoPosR : (0 : ℝ) < (R_lo : ℝ) := Nat.cast_pos.mpr hLo
  have hPerV : ∀ v ∈ B₃,
      (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        R_lo ≤ rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ≤ R_hi).card : ℝ) ≤
      72 * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ)) := by
    intro v _
    let Fv := (Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
      v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
      R_lo ≤ rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
      rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ≤ R_hi
    let dirsOf : ℕ → Finset (ℤ × ℤ) := fun q =>
      (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
        IsPrimitiveVec d ∧ rInfVec d = q
    let U := (Finset.Icc R_lo R_hi).biUnion dirsOf
    have hMap : ∀ pw ∈ Fv, primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) ∈ U := by
      intro pw hpw
      rcases Finset.mem_filter.mp hpw with ⟨_, _, hvw, _, _, hqLo, hqHi⟩
      set dv : ℤ × ℤ := ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))
      have hdvNe : dv ≠ (0, 0) := fun h0 => hvw (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
      refine Finset.mem_biUnion.mpr ⟨rInfVec (primVec dv), Finset.mem_Icc.mpr ⟨hqLo, hqHi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩,
          isPrimitiveVec_primVec hdvNe, rfl⟩⟩ <;> (unfold rInfVec; omega)
    have hFib : Fv.card = ∑ d ∈ U, (Fv.filter fun pw =>
        primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) = d).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMap]
      refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
    have hDisj : ((Finset.Icc R_lo R_hi : Finset ℕ) : Set ℕ).PairwiseDisjoint dirsOf := by
      intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hPerD : ∀ q ∈ Finset.Icc R_lo R_hi, ∀ d ∈ dirsOf q,
        ((Fv.filter fun pw =>
            primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) = d).card : ℝ) ≤
          9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2) := by
      intro q hq d hd
      have hq1 : 1 ≤ q := le_trans hLo (Finset.mem_Icc.mp hq).1
      have hqn : q ≤ n := le_trans (Finset.mem_Icc.mp hq).2 hHi
      have hPrim : IsPrimitiveVec d := (Finset.mem_filter.mp hd).2.1
      have hRq : rInfVec d = q := (Finset.mem_filter.mp hd).2.2
      let lineD := Finset.univ.filter fun u : Fin n × Fin n =>
        det2 d ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0
      have hSubProd : (Fv.filter fun pw =>
            primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) = d) ⊆ lineD ×ˢ lineD := by
        intro pw hpw
        rcases Finset.mem_filter.mp hpw with ⟨hF, hEqD⟩
        rcases Finset.mem_filter.mp hF with ⟨_, _, hvw, _, hCol, _, _⟩
        set dv : ℤ × ℤ := ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))
        have hdvNe : dv ≠ (0, 0) := fun h0 => hvw (Prod.ext
          (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
        have hDetDv : det2 d dv = 0 := by rw [← mul_primVec_eq dv, hEqD, det2_smul_right, det2_self, mul_zero]
        have hDet2 : det2 d ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
          unfold det2 at hDetDv ⊢; dsimp only [dv] at hDetDv; linarith
        have hDet1 : det2 d ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp
            (by unfold Collinear at hCol ⊢; linarith : Collinear (toZ v) (toZ pw.2) (toZ pw.1))
          have hC2 : det2 dv ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
            unfold Process.toZ at hC; unfold det2 at hC ⊢; dsimp only [dv]; linarith
          rw [← mul_primVec_eq dv, hEqD, det2_smul_left] at hC2
          exact (mul_eq_zero.mp hC2).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdvNe).ne')
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet2⟩⟩
      have hLineR : (lineD.card : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) := by
        have h1 : (lineD.card : ℝ) ≤ ((2 * (n / q) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_line_pts_through_pt_dir_le hq1 v hPrim hRq)
        push_cast at h1
        have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        have hDiv : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hOne : (1 : ℝ) ≤ (n : ℝ) / (q : ℝ) := (one_le_div hqPos).mpr (by exact_mod_cast hqn)
        linarith [show 2 * ((n : ℝ) / (q : ℝ)) + (n : ℝ) / (q : ℝ) = 3 * (n : ℝ) / (q : ℝ) by ring]
      have hCardLe : (Fv.filter fun pw =>
            primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) = d).card ≤
          lineD.card * lineD.card := by
        rw [← Finset.card_product]; exact Finset.card_le_card hSubProd
      calc _ ≤ (lineD.card : ℝ) * (lineD.card : ℝ) := by exact_mod_cast hCardLe
        _ ≤ (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) :=
            mul_le_mul hLineR hLineR (Nat.cast_nonneg _) (by positivity)
        _ = 9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2) := by ring
    change (Fv.card : ℝ) ≤ _
    rw [hFib, Nat.cast_sum, Finset.sum_biUnion hDisj]
    calc ∑ q ∈ Finset.Icc R_lo R_hi, ∑ d ∈ dirsOf q, _
        ≤ ∑ q ∈ Finset.Icc R_lo R_hi, (8 * (q : ℝ)) * (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := le_trans hLo (Finset.mem_Icc.mp hq).1
          have hDC : ((dirsOf q).card : ℝ) ≤ 8 * (q : ℝ) := by
            have hSub : dirsOf q ⊆ (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d => rInfVec d = q :=
              fun d hd => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.2⟩
            exact_mod_cast le_trans (Finset.card_le_card hSub) (card_vecs_rInfVec_eq_le hq1)
          calc ∑ d ∈ dirsOf q, _
              ≤ ∑ _d ∈ dirsOf q, (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := Finset.sum_le_sum (hPerD q hq)
            _ = ((dirsOf q).card : ℝ) * (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * (q : ℝ)) * (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hDC (by positivity)
      _ = 72 * ((n : ℝ) ^ 2) * (∑ q ∈ Finset.Icc R_lo R_hi, (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
          have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (le_trans hLo (Finset.mem_Icc.mp hq).1)
          field_simp [hqPos.ne']; ring
      _ ≤ 72 * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ q ∈ Finset.Icc R_lo R_hi, (1 : ℝ) / (q : ℝ)
              ≤ ∑ _q ∈ Finset.Icc R_lo R_hi, (1 : ℝ) / (R_lo : ℝ) :=
                Finset.sum_le_sum fun q hq =>
                  one_div_le_one_div_of_le hLoPosR (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
            _ = ((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  calc ∑ v ∈ B₃, _
      ≤ ∑ _v ∈ B₃, (72 * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ))) := Finset.sum_le_sum hPerV
    _ = 72 * (B₃.card : ℝ) * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Elementary `L¹`-around-mean bound: `∑_{x ∈ S} |g x - avg_S g| ≤ 2 * ∑_{x ∈ S} |g x|`. -/
lemma sum_abs_sub_avg_le_two_sum_abs {α : Type*} (S : Finset α) (g : α → ℝ) :
    (∑ x ∈ S, |g x - (if (S.card : ℝ) = 0 then 0 else (∑ y ∈ S, g y) / (S.card : ℝ))|) ≤
      2 * ∑ x ∈ S, |g x| := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]; simp
  · have hSPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    simp only [hSPos.ne', ↓reduceIte]
    calc ∑ x ∈ S, |g x - (∑ y ∈ S, g y) / (S.card : ℝ)|
        ≤ ∑ x ∈ S, (|g x| + |(∑ y ∈ S, g y) / (S.card : ℝ)|) :=
          Finset.sum_le_sum fun x _ => abs_sub _ _
      _ = (∑ x ∈ S, |g x|) + (S.card : ℝ) * |(∑ y ∈ S, g y) / (S.card : ℝ)| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ x ∈ S, |g x|) + |∑ y ∈ S, g y| := by
          rw [abs_div, abs_of_pos hSPos, mul_div_cancel₀ _ hSPos.ne']
      _ ≤ (∑ x ∈ S, |g x|) + ∑ y ∈ S, |g y| := add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ = 2 * ∑ x ∈ S, |g x| := by ring

/-- Elementary `L¹`-around-mean bound from uniform oscillation:
    if `|g x - g y| ≤ M` on `S`, then `∑_{x ∈ S} |g x - avg_S g| ≤ |S| * M`. -/
lemma sum_abs_sub_avg_le_card_mul_osc {α : Type*} (S : Finset α) (g : α → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hOsc : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M) :
    (∑ x ∈ S, |g x - (if (S.card : ℝ) = 0 then 0 else (∑ y ∈ S, g y) / (S.card : ℝ))|) ≤
      (S.card : ℝ) * M := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]; simp
  · have hSPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    simp only [hSPos.ne', ↓reduceIte]
    have hPer : ∀ x ∈ S, |g x - (∑ y ∈ S, g y) / (S.card : ℝ)| ≤ M := fun x hx => by
      have hEq : g x - (∑ y ∈ S, g y) / (S.card : ℝ) = (∑ y ∈ S, (g x - g y)) / (S.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hSPos.ne']
      rw [hEq, abs_div, abs_of_pos hSPos, div_le_iff₀ hSPos]
      calc |∑ y ∈ S, (g x - g y)|
          ≤ ∑ y ∈ S, |g x - g y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ S, M := Finset.sum_le_sum fun y hy => hOsc x hx y hy
        _ = M * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ x ∈ S, |g x - (∑ y ∈ S, g y) / (S.card : ℝ)|
        ≤ ∑ _x ∈ S, M := Finset.sum_le_sum hPer
      _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact character resonance identity: if `0 < D₀`, `D₀ ∣ a · e`, and `v - w = k₃ • e`,
    then `addChar2D D₀ a (v - w) = 1` (so `re = 1`, `im = 0`)! -/
lemma addChar2D_eq_one_of_dvd_dot {D₀ : ℕ} (hD₀ : 0 < D₀) (a e : ℤ × ℤ) (k₃ : ℤ)
    (hDvd : (D₀ : ℤ) ∣ (a.1 * e.1 + a.2 * e.2)) :
    addChar2D D₀ a (k₃ * e.1, k₃ * e.2) = 1 := by
  rcases hDvd with ⟨t, ht⟩
  unfold addChar2D
  have hDot : a.1 * (k₃ * e.1) + a.2 * (k₃ * e.2) = (D₀ : ℤ) * (k₃ * t) := by
    have : a.1 * (k₃ * e.1) + a.2 * (k₃ * e.2) = k₃ * (a.1 * e.1 + a.2 * e.2) := by ring
    rw [this, ht]; ring
  rw [hDot]
  have hDne : (D₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
  have hArg : (((2 * Real.pi * (((D₀ : ℤ) * (k₃ * t) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((k₃ * t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have hDneC : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
    field_simp [hDne, hDneC]
  rw [hArg]
  exact Complex.exp_int_mul_two_pi_mul_I (k₃ * t)

/-! ### 2. Exact Coupled `(k₁, k₃)` Parametrization & `∂C₁` Interior/Collar Partition -/

/-- Coupled `(k₁, k₃)` parameter set for far-disk Band-3 triples (`rInfVec (v - w) > R_disk`):
    `1 ≤ k₃ ≤ n / RB2`, `k₁ ≠ 0`, `k₁ ≠ k₃`, `|k₁| ≤ k₃ * (n / R_disk + 1)`. -/
def egloPairSet (n RB2 R_disk : ℕ) : Finset (ℤ × ℕ) :=
  let K_max := n / RB2
  let K_rat := n / R_disk + 1
  (Finset.Icc (-((K_max * K_rat : ℕ) : ℤ)) ((K_max * K_rat : ℕ) : ℤ) ×ˢ Finset.Icc 1 K_max).filter fun kk =>
    kk.1 ≠ 0 ∧ kk.1 ≠ (kk.2 : ℤ) ∧ kk.1.natAbs ≤ kk.2 * K_rat

/-- Candidate integer point `pZ(k₁, k₃, w, v) := w + k₁ * ((v - w) / k₃)`. -/
def egloPZ {n : ℕ} (k₁ : ℤ) (k₃ : ℕ) (w v : Fin n × Fin n) : ℤ × ℤ :=
  ((w.1.1 : ℤ) + k₁ * (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (k₃ : ℤ)),
   (w.2.1 : ℤ) + k₁ * (((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (k₃ : ℤ)))

/-- Exact integer shift bound for `egloPZ`: for any `(w₁, v₁), (w₂, v₂) ∈ B₂ × B₃` with
    `k₃ ∣ (vᵢ - wᵢ)` and `|k₁| ≤ k₃ * K_rat`, `|pZ(w₂, v₂) - pZ(w₁, v₁)|_∞ ≤ (1 + 2 * K_rat) * (n / m + 1)`. -/
lemma egloPZ_diff_le {n R0 M_dir m K_rat k₃ : ℕ} (hn : 0 < n) (hm : 0 < m) (hk₃ : 0 < k₃)
    {k₁ : ℤ} (hk1 : k₁.natAbs ≤ k₃ * K_rat)
    {B₂ B₃ : MicroSubCell R0 m} {w₁ w₂ v₁ v₂ : Fin n × Fin n}
    (hw₁ : w₁ ∈ microSubCellPts hn R0 M_dir hm B₂) (hw₂ : w₂ ∈ microSubCellPts hn R0 M_dir hm B₂)
    (hv₁ : v₁ ∈ microSubCellPts hn R0 M_dir hm B₃) (hv₂ : v₂ ∈ microSubCellPts hn R0 M_dir hm B₃)
    (hd1x : (k₃ : ℤ) ∣ ((v₁.1.1 : ℤ) - (w₁.1.1 : ℤ))) (hd1y : (k₃ : ℤ) ∣ ((v₁.2.1 : ℤ) - (w₁.2.1 : ℤ)))
    (hd2x : (k₃ : ℤ) ∣ ((v₂.1.1 : ℤ) - (w₂.1.1 : ℤ))) (hd2y : (k₃ : ℤ) ∣ ((v₂.2.1 : ℤ) - (w₂.2.1 : ℤ))) :
    |(egloPZ k₁ k₃ w₂ v₂).1 - (egloPZ k₁ k₃ w₁ v₁).1| ≤ (((1 + 2 * K_rat) * (n / m + 1) : ℕ) : ℤ) ∧
    |(egloPZ k₁ k₃ w₂ v₂).2 - (egloPZ k₁ k₃ w₁ v₁).2| ≤ (((1 + 2 * K_rat) * (n / m + 1) : ℕ) : ℤ) := by
  have hdw := microSubCellPts_coord_diff_le hn R0 M_dir hm B₂ hw₂ hw₁
  have hdv := microSubCellPts_coord_diff_le hn R0 M_dir hm B₃ hv₂ hv₁
  set L_m : ℕ := n / m + 1
  have hk₃Pos : (0 : ℤ) < (k₃ : ℤ) := Int.natCast_pos.mpr hk₃
  have hk1Z : |k₁| ≤ (k₃ : ℤ) * (K_rat : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hk1
  have hCoord : ∀ (a₁ a₂ b₁ b₂ : ℤ),
      |a₂ - a₁| ≤ (L_m : ℤ) → |b₂ - b₁| ≤ (L_m : ℤ) →
      (k₃ : ℤ) ∣ (b₁ - a₁) → (k₃ : ℤ) ∣ (b₂ - a₂) →
      |(a₂ + k₁ * ((b₂ - a₂) / (k₃ : ℤ))) - (a₁ + k₁ * ((b₁ - a₁) / (k₃ : ℤ)))| ≤
        (((1 + 2 * K_rat) * L_m : ℕ) : ℤ) := fun a₁ a₂ b₁ b₂ ha hb h1 h2 => by
    set d := (a₂ + k₁ * ((b₂ - a₂) / (k₃ : ℤ))) - (a₁ + k₁ * ((b₁ - a₁) / (k₃ : ℤ)))
    have hMul : (k₃ : ℤ) * d = (k₃ : ℤ) * (a₂ - a₁) + k₁ * ((b₂ - b₁) - (a₂ - a₁)) := by
      have hm1 := Int.mul_ediv_cancel' h1
      have hm2 := Int.mul_ediv_cancel' h2
      dsimp only [d]
      linear_combination k₁ * hm2 - k₁ * hm1
    have hAbsMul : (k₃ : ℤ) * |d| ≤ (k₃ : ℤ) * (((1 + 2 * K_rat) * L_m : ℕ) : ℤ) := by
      rw [← abs_of_pos hk₃Pos, ← abs_mul, abs_of_pos hk₃Pos, hMul]
      have hT1 : |(k₃ : ℤ) * (a₂ - a₁)| ≤ (k₃ : ℤ) * (L_m : ℤ) := by
        rw [abs_mul, abs_of_pos hk₃Pos]; exact mul_le_mul_of_nonneg_left ha hk₃Pos.le
      have hDiff : |(b₂ - b₁) - (a₂ - a₁)| ≤ 2 * (L_m : ℤ) := by
        have := abs_sub (b₂ - b₁) (a₂ - a₁); linarith
      have hT2 : |k₁ * ((b₂ - b₁) - (a₂ - a₁))| ≤ ((k₃ : ℤ) * (K_rat : ℤ)) * (2 * (L_m : ℤ)) := by
        rw [abs_mul]; exact mul_le_mul hk1Z hDiff (abs_nonneg _) (by positivity)
      have hTri := abs_add_le ((k₃ : ℤ) * (a₂ - a₁)) (k₁ * ((b₂ - b₁) - (a₂ - a₁)))
      push_cast; linarith
    exact le_of_mul_le_mul_left hAbsMul hk₃Pos
  exact ⟨hCoord _ _ _ _ (by dsimp only [L_m]; push_cast; linarith [hdw.1])
            (by dsimp only [L_m]; push_cast; linarith [hdv.1]) hd1x hd2x,
         hCoord _ _ _ _ (by dsimp only [L_m]; push_cast; linarith [hdw.2])
            (by dsimp only [L_m]; push_cast; linarith [hdv.2]) hd1y hd2y⟩

/-- Interior predicate for `(k₁, k₃)` relative to `(c₁, B₂, B₃)`:
    for EVERY `w ∈ B₂` and EVERY `v ∈ gridSubPts B₃ k₃ w`, `egloPZ k₁ k₃ w v` lands inside `C₁`! -/
def egloIsInteriorC1 {n m : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) (hm : 0 < m)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) (k₁ : ℤ) (k₃ : ℕ) : Prop :=
  ∀ w ∈ microSubCellPts hn R0 M_dir hm B₂,
    ∀ v ∈ gridSubPts (microSubCellPts hn R0 M_dir hm B₃) k₃ ((w.1.1 : ℤ), (w.2.1 : ℤ)),
      ∃ p ∈ paperRefinedCellPts hn R0 M_dir c₁,
        (p.1.1 : ℤ) = (egloPZ k₁ k₃ w v).1 ∧ (p.2.1 : ℤ) = (egloPZ k₁ k₃ w v).2

/-- Exact parameter extraction for any collinear triple `(p, w, v)` with `rInfVec (v - w) > R_disk`
    and `rInfVec (primVec (v - w)) > RB2`: yields a UNIQUE `(k₁, k₃) ∈ egloPairSet n RB2 R_disk`
    such that `gcdVec (v - w) = k₃` and `p = egloPZ k₁ k₃ w v`! -/
lemma eglo_triple_params_mem_pairSet {n RB2 R_disk : ℕ} (hRB2 : 1 ≤ RB2) (hRD : 1 ≤ R_disk)
    {v p w : Fin n × Fin n} (hvp : v ≠ p) (hvw : v ≠ w) (hpw : p ≠ w)
    (hCol : Collinear (toZ v) (toZ p) (toZ w))
    (hB3 : RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))))
    (hFar : R_disk < rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) :
    let dv : ℤ × ℤ := ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
    let k₃ : ℕ := gcdVec dv
    let e : ℤ × ℤ := primVec dv
    let k₁ : ℤ := Int.gcdA e.1 e.2 * ((p.1.1 : ℤ) - (w.1.1 : ℤ)) +
                  Int.gcdB e.1 e.2 * ((p.2.1 : ℤ) - (w.2.1 : ℤ))
    (k₁, k₃) ∈ egloPairSet n RB2 R_disk ∧
    1 ≤ k₃ ∧
    (k₃ : ℤ) ∣ dv.1 ∧ (k₃ : ℤ) ∣ dv.2 ∧
    IsPrimitiveVec (dv.1 / (k₃ : ℤ), dv.2 / (k₃ : ℤ)) ∧
    (p.1.1 : ℤ) = (egloPZ k₁ k₃ w v).1 ∧ (p.2.1 : ℤ) = (egloPZ k₁ k₃ w v).2 ∧
    (p.1.1 : ℤ) - (w.1.1 : ℤ) = k₁ * e.1 ∧ (p.2.1 : ℤ) - (w.2.1 : ℤ) = k₁ * e.2 := by
  intro dv k₃ e k₁
  have hdvNe : dv ≠ (0, 0) := fun h0 => hvw (Prod.ext
    (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
    (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
  have hk₃Pos : 1 ≤ k₃ := gcdVec_pos_of_ne_zero hdvNe
  have hPrim : IsPrimitiveVec e := isPrimitiveVec_primVec hdvNe
  have hMulEq := mul_primVec_eq dv
  have hdx : dv.1 = (k₃ : ℤ) * e.1 := (congrArg Prod.fst hMulEq).symm
  have hdy : dv.2 = (k₃ : ℤ) * e.2 := (congrArg Prod.snd hMulEq).symm
  have hdvdX : (k₃ : ℤ) ∣ dv.1 := ⟨e.1, hdx⟩
  have hdvdY : (k₃ : ℤ) ∣ dv.2 := ⟨e.2, hdy⟩
  have hDivX : dv.1 / (k₃ : ℤ) = e.1 := by rw [hdx, Int.mul_ediv_cancel_left _ (by omega)]
  have hDivY : dv.2 / (k₃ : ℤ) = e.2 := by rw [hdy, Int.mul_ediv_cancel_left _ (by omega)]
  have hPrimDiv : IsPrimitiveVec (dv.1 / (k₃ : ℤ), dv.2 / (k₃ : ℤ)) := by rw [hDivX, hDivY]; exact hPrim
  -- Express `p - w = k₁ • e` via Bézout!
  have hDet : det2 e ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
    have hC := (collinear_iff_det2_eq_zero _ _ _).mp
      (by unfold Collinear at hCol ⊢; linarith : Collinear (toZ w) (toZ v) (toZ p))
    change det2 dv ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 at hC
    rw [← mul_primVec_eq dv, det2_smul_left] at hC
    exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (by omega : k₃ ≠ 0))
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change (Int.gcd e.1 e.2) = 1 at hPrim; rw [hPrim] at hb; norm_num at hb; unfold det2 at hDet
  have hpx : (p.1.1 : ℤ) - (w.1.1 : ℤ) = k₁ * e.1 := by
    dsimp only [k₁]; linear_combination ((p.1.1 : ℤ) - (w.1.1 : ℤ)) * hb - Int.gcdB e.1 e.2 * hDet
  have hpy : (p.2.1 : ℤ) - (w.2.1 : ℤ) = k₁ * e.2 := by
    dsimp only [k₁]; linear_combination ((p.2.1 : ℤ) - (w.2.1 : ℤ)) * hb + Int.gcdA e.1 e.2 * hDet
  have hk1Ne0 : k₁ ≠ 0 := fun h0 => hpw (Prod.ext
    (Fin.ext (by rw [h0, zero_mul] at hpx; omega))
    (Fin.ext (by rw [h0, zero_mul] at hpy; omega)))
  have hk1NeK3 : k₁ ≠ (k₃ : ℤ) := fun hEq => hvp (Prod.ext
    (Fin.ext (by rw [hEq] at hpx; dsimp only [dv] at hdx; omega))
    (Fin.ext (by rw [hEq] at hpy; dsimp only [dv] at hdy; omega)))
  -- Range bounds on `k₃` and `k₁.natAbs`!
  have hRdv : rInfVec dv = k₃ * rInfVec e := by
    conv_lhs => rw [← mul_primVec_eq dv]
    unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]; rfl
  have hRdvLe : rInfVec dv ≤ n := by unfold rInfVec; dsimp only [dv]; omega
  have hk3Le : k₃ ≤ n / RB2 := (Nat.le_div_iff_mul_le hRB2).mpr
    (le_trans (Nat.mul_le_mul_left k₃ (Nat.le_of_lt hB3)) (hRdv ▸ hRdvLe))
  have hRpw : rInfVec ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = k₁.natAbs * rInfVec e := by
    rw [hpx, hpy]; unfold rInfVec; simp only [Int.natAbs_mul, Nat.mul_max_mul_left]
  have hRpwLe : rInfVec ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ n := by
    unfold rInfVec; omega
  have hKrat : k₁.natAbs ≤ k₃ * (n / R_disk + 1) := by
    have h1 : k₁.natAbs * R_disk ≤ k₁.natAbs * (k₃ * rInfVec e) :=
      Nat.mul_le_mul_left _ (hRdv ▸ hFar.le)
    have h2 : k₁.natAbs * (k₃ * rInfVec e) = k₃ * (k₁.natAbs * rInfVec e) := by ring
    have h3 : k₃ * (k₁.natAbs * rInfVec e) ≤ k₃ * n :=
      Nat.mul_le_mul_left _ (hRpw ▸ hRpwLe)
    have hNlt : n ≤ (n / R_disk + 1) * R_disk := by
      have hdm := Nat.div_add_mod n R_disk; have hrm := Nat.mod_lt n hRD
      rw [Nat.add_mul, one_mul, mul_comm (n / R_disk) R_disk]; omega
    have h4 : k₃ * n ≤ (k₃ * (n / R_disk + 1)) * R_disk := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left k₃ hNlt
    exact Nat.le_of_mul_le_mul_right (le_trans h1 (h2 ▸ le_trans h3 h4)) hRD
  have hk1Icc : k₁.natAbs ≤ (n / RB2) * (n / R_disk + 1) :=
    le_trans hKrat (Nat.mul_le_mul_right _ hk3Le)
  have hMem : (k₁, k₃) ∈ egloPairSet n RB2 R_disk := by
    unfold egloPairSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨hk₃Pos, hk3Le⟩⟩, hk1Ne0, hk1NeK3, hKrat⟩ <;> omega
  have hpz1 : (p.1.1 : ℤ) = (egloPZ k₁ k₃ w v).1 := by
    unfold egloPZ; dsimp only; change (p.1.1 : ℤ) = (w.1.1 : ℤ) + k₁ * (dv.1 / (k₃ : ℤ))
    rw [hDivX]; linarith
  have hpz2 : (p.2.1 : ℤ) = (egloPZ k₁ k₃ w v).2 := by
    unfold egloPZ; dsimp only; change (p.2.1 : ℤ) = (w.2.1 : ℤ) + k₁ * (dv.2 / (k₃ : ℤ))
    rw [hDivY]; linarith
  exact ⟨hMem, hk₃Pos, hdvdX, hdvdY, hPrimDiv, hpz1, hpz2, hpx, hpy⟩

/-- **Exact Interior Bijection**: for a far-disk micro-cell `B₂` (`Δ₀ > R_disk + 2 * L_m`),
    and ANY `(k₁, k₃) ∈ egloPairSet` satisfying `egloIsInteriorC1 c₁ B₂ B₃ k₁ k₃`,
    for ANY `w ∈ B₂` the `(k₁, k₃)` fiber of collinear triples `(p, v) ∈ C₁ × B₃`
    (with arbitrary extra predicate `Q` on `e = primVec (v - w)`) is in EXACT bijection
    with `v ∈ (gridSubPts B₃ k₃ w).filter (fun v => IsPrimitiveVec ((v - w)/k₃) ∧ Q ((v - w)/k₃))`! -/
lemma eglo_interior_fiber_sum_eq {n R0 M_dir RB2 m R_disk : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hRD : 1 ≤ R_disk)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m)
    {w₀ v₀ : Fin n × Fin n}
    (hw₀ : w₀ ∈ microSubCellPts hn R0 M_dir hm B₂) (hv₀ : v₀ ∈ microSubCellPts hn R0 M_dir hm B₃)
    (hFar0 : R_disk + 2 * (n / m + 1) < rInfVec ((v₀.1.1 : ℤ) - (w₀.1.1 : ℤ), (v₀.2.1 : ℤ) - (w₀.2.1 : ℤ)))
    {k₁ : ℤ} {k₃ : ℕ} (hkk : (k₁, k₃) ∈ egloPairSet n RB2 R_disk)
    (hInt : egloIsInteriorC1 hn R0 M_dir hm c₁ B₂ B₃ k₁ k₃)
    (Q : (ℤ × ℤ) → Prop) {α : Type*} [AddCommMonoid α] (f : (Fin n × Fin n) → α)
    {w : Fin n × Fin n} (hw : w ∈ microSubCellPts hn R0 M_dir hm B₂) :
    (∑ pv ∈ (paperRefinedCellPts hn R0 M_dir c₁ ×ˢ microSubCellPts hn R0 M_dir hm B₃).filter (fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        gcdVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = k₃ ∧
        (pv.1.1.1 : ℤ) = (egloPZ k₁ k₃ w pv.2).1 ∧ (pv.1.2.1 : ℤ) = (egloPZ k₁ k₃ w pv.2).2 ∧
        Q (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))),
      f pv.2) =
    ∑ v ∈ (gridSubPts (microSubCellPts hn R0 M_dir hm B₃) k₃ ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter (fun v =>
        let e : ℤ × ℤ := (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (k₃ : ℤ))
        IsPrimitiveVec e ∧ Q e),
      f v := by
  have hkMem := Finset.mem_filter.mp hkk
  have hk3Pos : 1 ≤ k₃ := (Finset.mem_Icc.mp (Finset.mem_product.mp hkMem.1).2).1
  have hk1Ne0 : k₁ ≠ 0 := hkMem.2.1
  have hk1NeK3 : k₁ ≠ (k₃ : ℤ) := hkMem.2.2.1
  refine Finset.sum_bij (fun pv _ => pv.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro pv hpv
    rcases Finset.mem_filter.mp hpv with ⟨hProd, _, hvw, _, _, hGcd, _, _, hQ⟩
    have hvB := (Finset.mem_product.mp hProd).2
    set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
    have hdvNe : dv ≠ (0, 0) := fun h0 => hvw (Prod.ext
      (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
      (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
    have hMul := mul_primVec_eq dv; rw [hGcd] at hMul
    have hx : dv.1 = (k₃ : ℤ) * (primVec dv).1 := (congrArg Prod.fst hMul).symm
    have hy : dv.2 = (k₃ : ℤ) * (primVec dv).2 := (congrArg Prod.snd hMul).symm
    have hDivX : dv.1 / (k₃ : ℤ) = (primVec dv).1 := by rw [hx, Int.mul_ediv_cancel_left _ (by omega)]
    have hDivY : dv.2 / (k₃ : ℤ) = (primVec dv).2 := by rw [hy, Int.mul_ediv_cancel_left _ (by omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvB, ⟨(primVec dv).1, hx⟩, ⟨(primVec dv).2, hy⟩⟩, ?_⟩
    dsimp only
    change IsPrimitiveVec (dv.1 / (k₃ : ℤ), dv.2 / (k₃ : ℤ)) ∧ Q (dv.1 / (k₃ : ℤ), dv.2 / (k₃ : ℤ))
    rw [hDivX, hDivY]
    exact ⟨isPrimitiveVec_primVec hdvNe, hQ⟩
  · intro pv₁ hpv₁ pv₂ hpv₂ hEqV
    rcases Finset.mem_filter.mp hpv₁ with ⟨_, _, _, _, _, _, hp1x, hp1y, _⟩
    rcases Finset.mem_filter.mp hpv₂ with ⟨_, _, _, _, _, _, hp2x, hp2y, _⟩
    rw [hEqV] at hp1x hp1y
    have hpEq : pv₁.1 = pv₂.1 := Prod.ext (Fin.ext (Int.ofNat.inj (hp1x.trans hp2x.symm)))
      (Fin.ext (Int.ofNat.inj (hp1y.trans hp2y.symm)))
    exact Prod.ext hpEq hEqV
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvGrid, hPrimE, hQE⟩
    rcases Finset.mem_filter.mp hvGrid with ⟨hvB, hdvdX, hdvdY⟩
    set dv : ℤ × ℤ := ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
    set e : ℤ × ℤ := (dv.1 / (k₃ : ℤ), dv.2 / (k₃ : ℤ))
    have hFar : R_disk < rInfVec dv := by
      have hDiff := rInfVec_diff_micro_le hn hm hw hw₀ hvB hv₀
      have h1 := (abs_le.mp hDiff).1; dsimp only [dv]; omega
    have hvw : v ≠ w := fun hEq => by
      have h0 : rInfVec dv = 0 := by subst hEq; simp [dv, rInfVec]
      omega
    have hdvX : dv.1 = (k₃ : ℤ) * e.1 := (Int.mul_ediv_cancel' hdvdX).symm
    have hdvY : dv.2 = (k₃ : ℤ) * e.2 := (Int.mul_ediv_cancel' hdvdY).symm
    have hGcd : gcdVec dv = k₃ := by
      unfold gcdVec; rw [hdvX, hdvY, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
      change k₃ * Int.gcd e.1 e.2 = k₃
      change Int.gcd e.1 e.2 = 1 at hPrimE; rw [hPrimE, mul_one]
    have hPrimEq : primVec dv = e := by
      unfold primVec; rw [hGcd]
    obtain ⟨p, hpC1, hpx, hpy⟩ := hInt w hw v hvGrid
    have hpwX : (p.1.1 : ℤ) - (w.1.1 : ℤ) = k₁ * e.1 := by unfold egloPZ at hpx; dsimp only at hpx; linarith
    have hpwY : (p.2.1 : ℤ) - (w.2.1 : ℤ) = k₁ * e.2 := by unfold egloPZ at hpy; dsimp only at hpy; linarith
    have heNe : e ≠ (0, 0) := fun h0 => hvw (Prod.ext
      (Fin.ext (by have := congrArg Prod.fst h0; rw [this, mul_zero] at hdvX; dsimp only [dv] at hdvX; omega))
      (Fin.ext (by have := congrArg Prod.snd h0; rw [this, mul_zero] at hdvY; dsimp only [dv] at hdvY; omega)))
    have hpw : p ≠ w := fun hEq => heNe (Prod.ext
      (by have h0 : k₁ * e.1 = 0 := by subst hEq; omega
          exact (mul_eq_zero.mp h0).resolve_left hk1Ne0)
      (by have h0 : k₁ * e.2 = 0 := by subst hEq; omega
          exact (mul_eq_zero.mp h0).resolve_left hk1Ne0))
    have hvp : v ≠ p := fun hEq => heNe (Prod.ext
      (by have h0 : ((k₃ : ℤ) - k₁) * e.1 = 0 := by subst hEq; dsimp only [dv] at hdvX; linarith
          exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hk1NeK3.symm))
      (by have h0 : ((k₃ : ℤ) - k₁) * e.2 = 0 := by subst hEq; dsimp only [dv] at hdvY; linarith
          exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hk1NeK3.symm)))
    have hCol : Collinear (toZ v) (toZ p) (toZ w) := by
      unfold Collinear Process.toZ; dsimp only
      have h1 : (p.1.1 : ℤ) - (v.1.1 : ℤ) = (k₁ - (k₃ : ℤ)) * e.1 := by dsimp only [dv] at hdvX; linarith
      have h2 : (p.2.1 : ℤ) - (v.2.1 : ℤ) = (k₁ - (k₃ : ℤ)) * e.2 := by dsimp only [dv] at hdvY; linarith
      have h3 : (w.1.1 : ℤ) - (v.1.1 : ℤ) = -(k₃ : ℤ) * e.1 := by dsimp only [dv] at hdvX; linarith
      have h4 : (w.2.1 : ℤ) - (v.2.1 : ℤ) = -(k₃ : ℤ) * e.2 := by dsimp only [dv] at hdvY; linarith
      rw [h1, h2, h3, h4]; ring
    refine ⟨(p, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC1, hvB⟩,
      hvp, hvw, hpw, hCol, hGcd, hpx, hpy, ?_⟩, rfl⟩
    rw [hPrimEq]; exact hQE

/-- **Non-Interior Collar Membership**: if `¬ egloIsInteriorC1 c₁ B₂ B₃ k₁ k₃` and
    `(k₁, k₃) ∈ egloPairSet n RB2 R_disk`, then EVERY `(p, v) ∈ C₁ × B₃` with `w ∈ B₂`,
    `k₃ ∣ (v - w)`, and `p = egloPZ k₁ k₃ w v` has `p` in the `2 * L_col` boundary collar of `c₁`! -/
lemma eglo_noninterior_mem_collar {n R0 M_dir RB2 m R_disk : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hm : 0 < m)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m)
    {k₁ : ℤ} {k₃ : ℕ} (hkk : (k₁, k₃) ∈ egloPairSet n RB2 R_disk)
    (hNotInt : ¬ egloIsInteriorC1 hn R0 M_dir hm c₁ B₂ B₃ k₁ k₃)
    {w p v : Fin n × Fin n}
    (hw : w ∈ microSubCellPts hn R0 M_dir hm B₂)
    (hp : p ∈ paperRefinedCellPts hn R0 M_dir c₁)
    (hv : v ∈ microSubCellPts hn R0 M_dir hm B₃)
    (hdvdX : (k₃ : ℤ) ∣ ((v.1.1 : ℤ) - (w.1.1 : ℤ)))
    (hdvdY : (k₃ : ℤ) ∣ ((v.2.1 : ℤ) - (w.2.1 : ℤ)))
    (hpx : (p.1.1 : ℤ) = (egloPZ k₁ k₃ w v).1) (hpy : (p.2.1 : ℤ) = (egloPZ k₁ k₃ w v).2) :
    let L_col : ℕ := (1 + 2 * (n / R_disk + 1)) * (n / m + 1)
    let hB := paperRefinedCellPts_eq_linearBands hn hM c₁
    let a := hB.choose
    let b := hB.choose_spec.choose
    let c0 := hB.choose_spec.choose_spec.choose
    let d0 := hB.choose_spec.choose_spec.choose_spec.choose
    let bands := hB.choose_spec.choose_spec.choose_spec.choose_spec.choose
    p ∈ linearStrip n 1 0 (a : ℤ) (2 * L_col) ∪ linearStrip n 1 0 (b : ℤ) (2 * L_col) ∪
        linearStrip n 0 1 (c0 : ℤ) (2 * L_col) ∪ linearStrip n 0 1 (d0 : ℤ) (2 * L_col) ∪
        (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
          linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L_col) ∪
          linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L_col)) := by
  intro L_col
  have hkMem := Finset.mem_filter.mp hkk
  have hk3Pos : 0 < k₃ := (Finset.mem_Icc.mp (Finset.mem_product.mp hkMem.1).2).1
  have hk1Rat : k₁.natAbs ≤ k₃ * (n / R_disk + 1) := hkMem.2.2.2
  unfold egloIsInteriorC1 at hNotInt
  push Not at hNotInt
  rcases hNotInt with ⟨w1, hw1, v1, hv1Grid, hNoP⟩
  rcases Finset.mem_filter.mp hv1Grid with ⟨hv1, hdvd1X, hdvd1Y⟩
  have hDiff := egloPZ_diff_le hn hm hk3Pos hk1Rat hw hw1 hv hv1 hdvdX hdvdY hdvd1X hdvd1Y
  set dx : ℤ := (egloPZ k₁ k₃ w1 v1).1 - (egloPZ k₁ k₃ w v).1
  set dy : ℤ := (egloPZ k₁ k₃ w1 v1).2 - (egloPZ k₁ k₃ w v).2
  have hOut : ¬ (∃ q : Fin n × Fin n, (q.1.1 : ℤ) = (p.1.1 : ℤ) + dx ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) + dy ∧
      q ∈ paperRefinedCellPts hn R0 M_dir c₁) := by
    rintro ⟨q, hqx, hqy, hqC1⟩
    exact hNoP q hqC1 (by dsimp only [dx] at hqx; linarith) (by dsimp only [dy] at hqy; linarith)
  exact mem_collar_of_cell_shift (L := L_col) hn hM c₁ hp dx dy hDiff.1 hDiff.2 hOut

/-- **Closed-Form Möbius Sum over `egloPairSet`**:
    Summing the per-`(k₁, k₃)` Möbius box bound `B_err(k₃)` (with `L ≤ n / m + 1` and
    `n / L + 1 ≤ 2 * m` from `microSubCellPts_eq_fullSquare_linearBands`) over ALL
    `(k₁, k₃) ∈ egloPairSet n RB2 R_disk` gives a clean closed-form bound! -/
lemma eglo_mobius_pairSet_sum_le {n RB2 R_disk m H D₀ D_cut : ℕ}
    (hn2 : 2 ≤ n) (_hRB2 : 1 ≤ RB2)
    (L : ℕ) (hLLe : L ≤ n / m + 1) (hNDivLe : n / L + 1 ≤ 2 * m) :
    let K_max := n / RB2
    let K_rat := n / R_disk + 1
    let L_m := n / m + 1
    (∑ kk ∈ egloPairSet n RB2 R_disk,
      (2 * ((2 + 10 * H : ℕ) : ℝ) *
          ((D₀ : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) +
        8 * (((L : ℝ) / (kk.2 : ℝ)) ^ 2) / (D_cut : ℝ) +
        16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) +
        16 * (((n / L + 1 : ℕ) : ℝ) ^ 2))) ≤
      2 * (K_rat : ℝ) * (
        2 * ((2 + 10 * H : ℕ) : ℝ) *
          ((D₀ : ℝ) * (K_max : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
           ((D₀ : ℝ) ^ 2) * ((K_max : ℝ) ^ 2) * (D_cut : ℝ)) +
        8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) +
        32 * (m : ℝ) * (K_max : ℝ) * (L_m : ℝ) +
        64 * ((m : ℝ) ^ 2) * ((K_max : ℝ) ^ 2)) := by
  intro K_max K_rat L_m
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hLR : (L : ℝ) ≤ (L_m : ℝ) := by exact_mod_cast hLLe
  have hNDR : ((n / L + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hNDivLe
  -- Group `egloPairSet` by `k₃ ∈ Icc 1 K_max`!
  let B_fun : ℕ → ℝ := fun k₃ =>
    2 * ((2 + 10 * H : ℕ) : ℝ) *
      ((D₀ : ℝ) * ((L_m : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) +
    8 * (((L_m : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
    16 * (2 * (m : ℝ)) * ((L_m : ℝ) / (k₃ : ℝ)) +
    16 * ((2 * (m : ℝ)) ^ 2)
  have hTermLe : ∀ kk ∈ egloPairSet n RB2 R_disk,
      (2 * ((2 + 10 * H : ℕ) : ℝ) *
          ((D₀ : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) +
        8 * (((L : ℝ) / (kk.2 : ℝ)) ^ 2) / (D_cut : ℝ) +
        16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) +
        16 * (((n / L + 1 : ℕ) : ℝ) ^ 2)) ≤ B_fun kk.2 := fun kk _ => by
    have hDivLe : (L : ℝ) / (kk.2 : ℝ) ≤ (L_m : ℝ) / (kk.2 : ℝ) :=
      div_le_div_of_nonneg_right hLR (Nat.cast_nonneg _)
    have hSqLe : ((L : ℝ) / (kk.2 : ℝ)) ^ 2 ≤ ((L_m : ℝ) / (kk.2 : ℝ)) ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) kk.2)]
    have hA : (D₀ : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) ≤
        (D₀ : ℝ) * ((L_m : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivLe (Nat.cast_nonneg _)) (by linarith)
    have hB : 8 * (((L : ℝ) / (kk.2 : ℝ)) ^ 2) / (D_cut : ℝ) ≤
        8 * (((L_m : ℝ) / (kk.2 : ℝ)) ^ 2) / (D_cut : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqLe (by norm_num)) (Nat.cast_nonneg _)
    have hC : 16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) ≤
        16 * (2 * (m : ℝ)) * ((L_m : ℝ) / (kk.2 : ℝ)) := by
      have h1 := mul_le_mul hNDR hDivLe (by positivity) (by positivity)
      linarith [show 16 * (((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (kk.2 : ℝ))) =
                  16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (kk.2 : ℝ)) by ring,
                show 16 * (2 * (m : ℝ) * ((L_m : ℝ) / (kk.2 : ℝ))) =
                  16 * (2 * (m : ℝ)) * ((L_m : ℝ) / (kk.2 : ℝ)) by ring]
    have hD : 16 * (((n / L + 1 : ℕ) : ℝ) ^ 2) ≤ 16 * ((2 * (m : ℝ)) ^ 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n / L + 1)]
    dsimp only [B_fun]
    have hHNN : (0 : ℝ) ≤ 2 * ((2 + 10 * H : ℕ) : ℝ) := by positivity
    nlinarith
  have hMap : ∀ kk ∈ egloPairSet n RB2 R_disk, kk.2 ∈ Finset.Icc 1 K_max := fun kk hkk =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hkk).1).2
  have hFibCard : ∀ k₃ ∈ Finset.Icc 1 K_max,
      ((egloPairSet n RB2 R_disk).filter fun kk => kk.2 = k₃).card ≤ 2 * k₃ * K_rat := fun k₃ _ => by
    have hSub : ((egloPairSet n RB2 R_disk).filter fun kk => kk.2 = k₃).card ≤
        ((Finset.Icc (-((k₃ * K_rat : ℕ) : ℤ)) ((k₃ * K_rat : ℕ) : ℤ)).erase 0).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro kk hkk
        rcases Finset.mem_filter.mp hkk with ⟨hMem, hEq⟩
        rcases Finset.mem_filter.mp hMem with ⟨_, hNe0, _, hAbs⟩
        rw [hEq] at hAbs
        dsimp only [K_rat]
        exact Finset.mem_erase.mpr ⟨hNe0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · intro x hx y hy hFst
        exact Prod.ext hFst ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hCard : ((Finset.Icc (-((k₃ * K_rat : ℕ) : ℤ)) ((k₃ * K_rat : ℕ) : ℤ)).erase 0).card = 2 * k₃ * K_rat := by
      set M : ℕ := k₃ * K_rat
      have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by linarith, hM0⟩), Int.card_Icc]
      have hSpan : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hSpan, Int.toNat_natCast]; dsimp only [M]; ring_nf; omega
    omega
  have hStep1 : (∑ kk ∈ egloPairSet n RB2 R_disk, B_fun kk.2) ≤
      ∑ k₃ ∈ Finset.Icc 1 K_max, (2 * (k₃ : ℝ) * (K_rat : ℝ)) * B_fun k₃ := by
    rw [← Finset.sum_fiberwise_of_maps_to hMap]
    refine Finset.sum_le_sum fun k₃ hk₃ => ?_
    have hConst : ∑ kk ∈ (egloPairSet n RB2 R_disk).filter (fun kk => kk.2 = k₃), B_fun kk.2 =
        (((egloPairSet n RB2 R_disk).filter (fun kk => kk.2 = k₃)).card : ℝ) * B_fun k₃ := by
      rw [Finset.sum_congr rfl (fun kk hkk => by rw [(Finset.mem_filter.mp hkk).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hConst]
    refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [B_fun]; positivity)
    exact_mod_cast hFibCard k₃ hk₃
  -- Simplify `(2 * k₃ * K_rat) * B_fun k₃` and sum over `k₃ ∈ Icc 1 K_max`!
  have hSumK3 : (∑ k₃ ∈ Finset.Icc 1 K_max, (k₃ : ℝ)) ≤ (K_max : ℝ) ^ 2 := by
    calc ∑ k₃ ∈ Finset.Icc 1 K_max, (k₃ : ℝ)
        ≤ ∑ _k₃ ∈ Finset.Icc 1 K_max, (K_max : ℝ) :=
          Finset.sum_le_sum fun k₃ hk₃ => by exact_mod_cast (Finset.mem_Icc.mp hk₃).2
      _ = ((Finset.Icc 1 K_max).card : ℝ) * (K_max : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_max : ℝ) * (K_max : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ = (K_max : ℝ) ^ 2 := by ring
  have hSumInv : (∑ k₃ ∈ Finset.Icc 1 K_max, (1 : ℝ) / (k₃ : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    have hKLeN : K_max ≤ n := Nat.div_le_self n RB2
    have hSub : Finset.Icc 1 K_max ⊆ Finset.Icc 1 n := fun k hk => by
      have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hKLeN⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity)
      (harmonic_sum_bounds (by omega : 1 ≤ n)).2
  have hSum1 : ((Finset.Icc 1 K_max).card : ℝ) ≤ (K_max : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hEq : (∑ k₃ ∈ Finset.Icc 1 K_max, (2 * (k₃ : ℝ) * (K_rat : ℝ)) * B_fun k₃) =
      2 * (K_rat : ℝ) * (
        2 * ((2 + 10 * H : ℕ) : ℝ) *
          ((D₀ : ℝ) * ((Finset.Icc 1 K_max).card : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
           ((D₀ : ℝ) ^ 2) * (∑ k₃ ∈ Finset.Icc 1 K_max, (k₃ : ℝ)) * (D_cut : ℝ)) +
        8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (∑ k₃ ∈ Finset.Icc 1 K_max, (1 : ℝ) / (k₃ : ℝ)) +
        32 * (m : ℝ) * ((Finset.Icc 1 K_max).card : ℝ) * (L_m : ℝ) +
        64 * ((m : ℝ) ^ 2) * (∑ k₃ ∈ Finset.Icc 1 K_max, (k₃ : ℝ))) := by
    have hInner : ∀ k₃ ∈ Finset.Icc 1 K_max,
        (2 * (k₃ : ℝ) * (K_rat : ℝ)) * B_fun k₃ =
        2 * (K_rat : ℝ) * (
          2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ))) +
          2 * ((2 + 10 * H : ℕ) : ℝ) * (((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) * (k₃ : ℝ) +
          8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * ((1 : ℝ) / (k₃ : ℝ)) +
          32 * (m : ℝ) * (L_m : ℝ) +
          64 * ((m : ℝ) ^ 2) * (k₃ : ℝ)) := fun k₃ hk₃ => by
      have hkPos : (0 : ℝ) < (k₃ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk₃).1
      dsimp only [B_fun]
      field_simp [hkPos.ne']; ring
    rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  calc ∑ kk ∈ egloPairSet n RB2 R_disk, _
      ≤ ∑ kk ∈ egloPairSet n RB2 R_disk, B_fun kk.2 := Finset.sum_le_sum hTermLe
    _ ≤ ∑ k₃ ∈ Finset.Icc 1 K_max, (2 * (k₃ : ℝ) * (K_rat : ℝ)) * B_fun k₃ := hStep1
    _ = _ := hEq
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (D₀ : ℝ) * ((Finset.Icc 1 K_max).card : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) ≤
            (D₀ : ℝ) * (K_max : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hSum1 (Nat.cast_nonneg D₀)
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (L_m : ℝ) * (1 + Real.log (n : ℝ)))
          linarith [show (D₀ : ℝ) * ((Finset.Icc 1 K_max).card : ℝ) * ((L_m : ℝ) * (1 + Real.log (n : ℝ))) =
                      (D₀ : ℝ) * ((Finset.Icc 1 K_max).card : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) by ring,
                    show (D₀ : ℝ) * (K_max : ℝ) * ((L_m : ℝ) * (1 + Real.log (n : ℝ))) =
                      (D₀ : ℝ) * (K_max : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) by ring]
        have h2 : ((D₀ : ℝ) ^ 2) * (∑ k₃ ∈ Finset.Icc 1 K_max, (k₃ : ℝ)) * (D_cut : ℝ) ≤
            ((D₀ : ℝ) ^ 2) * ((K_max : ℝ) ^ 2) * (D_cut : ℝ) := by
          have := mul_le_mul_of_nonneg_left hSumK3 (sq_nonneg (D₀ : ℝ))
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg D_cut)
        have h3 : 8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (∑ k₃ ∈ Finset.Icc 1 K_max, (1 : ℝ) / (k₃ : ℝ)) ≤
            8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hSumInv (by positivity)
        have h4 : 32 * (m : ℝ) * ((Finset.Icc 1 K_max).card : ℝ) * (L_m : ℝ) ≤
            32 * (m : ℝ) * (K_max : ℝ) * (L_m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hSum1 (by positivity : (0 : ℝ) ≤ 32 * (m : ℝ))
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg L_m)
        have h5 : 64 * ((m : ℝ) ^ 2) * (∑ k₃ ∈ Finset.Icc 1 K_max, (k₃ : ℝ)) ≤
            64 * ((m : ℝ) ^ 2) * ((K_max : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hSumK3 (by positivity)
        have hHNN : (0 : ℝ) ≤ 2 * ((2 + 10 * H : ℕ) : ℝ) := by positivity
        nlinarith

/-! ### 3. Shared Finite-`n` Error Bounds & Unweighted `egloT2` / `egloT1` `L¹` Oscillation -/

/-- Shared explicit collar strip error bound for `L_col = (1 + 2 * (n / R_disk + 1)) * (n / m + 1)`. -/
noncomputable def egloCollarStripErr (n R0 RB2 m R_disk B₃_card : ℕ) : ℝ :=
  let L_col : ℕ := (1 + 2 * (n / R_disk + 1)) * (n / m + 1)
  let m_col : ℕ := max 1 (n / max 1 (2 * L_col))
  let s : ℝ := Real.sqrt (m_col : ℝ)
  (B₃_card : ℝ) * (4 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
    (20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s +
     100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
     300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
     36 * ((n : ℝ) ^ 2) / (RB2 : ℝ))

/-- Shared explicit Möbius box-oscillation bound summed over `egloPairSet` and multiplied by `n²`. -/
noncomputable def egloMobiusErr (n R0 RB2 m R_disk D_cut D₀ : ℕ) : ℝ :=
  let H := Fintype.card (PaperBand1DirIdx R0) + 2
  let K_max := n / RB2
  let K_rat := n / R_disk + 1
  let L_m := n / m + 1
  ((n : ℝ) ^ 2) * (2 * (K_rat : ℝ) * (
    2 * ((2 + 10 * H : ℕ) : ℝ) *
      ((D₀ : ℝ) * (K_max : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
       ((D₀ : ℝ) ^ 2) * ((K_max : ℝ) ^ 2) * (D_cut : ℝ)) +
    8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) +
    32 * (m : ℝ) * (K_max : ℝ) * (L_m : ℝ) +
    64 * ((m : ℝ) ^ 2) * ((K_max : ℝ) ^ 2)))

/-- Shared explicit near-disk error bound (`R_disk' = min n (R_disk + 4 * L_m)`). -/
noncomputable def egloNearDiskErr (n m R_disk B₃_card : ℕ) : ℝ :=
  48 * (B₃_card : ℝ) * (n : ℝ) * ((min n (R_disk + 4 * (n / m + 1)) : ℕ) : ℝ) * (1 + Real.log (n : ℝ))

/-- Shared explicit `q`-annulus error bound around cutoff `R_cut` (`δ = (4 * L_m * R_cut) / R_disk`). -/
noncomputable def egloAnnulusErr (n m R_disk R_cut B₃_card : ℕ) : ℝ :=
  let δ := (4 * (n / m + 1) * R_cut) / R_disk
  let R_lo := max 1 (R_cut - δ)
  let R_hi := min n (R_cut + δ)
  72 * (B₃_card : ℝ) * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ))

/-- Shared explicit Range-1 non-resonant error bound (`band3_range1_nonres_sum_le`). -/
noncomputable def egloRange1NonResErr (n m D₀ R_2 B₃_card : ℕ) : ℝ :=
  288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * ((n / m + 1 : ℕ) : ℝ) * (R_2 : ℝ) +
  144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) +
  24 * (B₃_card : ℝ) * (n : ℝ) * (R_2 : ℝ)

/-- Helper: swap `∑ w ∈ C₂, #{(p, v) ∈ C₁ × B : P p w v}` to `∑ v ∈ B, #{(p, w) ∈ S₁ × univ : P p w v}`. -/
lemma sum_card_C1B_le_sum_card_S1_univ_B {n : ℕ}
    (C₁ C₂ B S₁ : Finset (Fin n × Fin n)) (P : (Fin n × Fin n) → (Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (hSub1 : ∀ p w v, p ∈ C₁ → w ∈ C₂ → v ∈ B → P p w v → p ∈ S₁) :
    (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv => P pv.1 w pv.2).card : ℝ)) ≤
      ∑ v ∈ B, (((S₁ ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun pw => P pw.1 pw.2 v).card : ℝ) := by
  norm_cast
  have hL : (∑ w ∈ C₂, ((C₁ ×ˢ B).filter fun pv => P pv.1 w pv.2).card) =
      ∑ w ∈ C₂, ∑ v ∈ B, (C₁.filter fun p => P p w v).card := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B)
      (fun pv hpv => (Finset.mem_product.mp (Finset.mem_filter.mp hpv).1).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun pv _ => pv.1) ?_ ?_ ?_
    · intro pv hpv
      rcases Finset.mem_filter.mp hpv with ⟨h1, hEq⟩
      rcases Finset.mem_filter.mp h1 with ⟨hProd, hP⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hProd).1, hEq ▸ hP⟩
    · intro x hx y hy hEq
      exact Prod.ext hEq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hP⟩
      exact ⟨(p, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hv⟩, hP⟩, rfl⟩, rfl⟩
  have hR : (∑ v ∈ B, ((S₁ ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun pw => P pw.1 pw.2 v).card) =
      ∑ v ∈ B, ∑ w ∈ (Finset.univ : Finset (Fin n × Fin n)), (S₁.filter fun p => P p w v).card := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun pw _ => pw.1) ?_ ?_ ?_
    · intro pw hpw
      rcases Finset.mem_filter.mp hpw with ⟨h1, hEq⟩
      rcases Finset.mem_filter.mp h1 with ⟨hProd, hP⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hProd).1, hEq ▸ hP⟩
    · intro x hx y hy hEq
      exact Prod.ext hEq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hP⟩
      exact ⟨(p, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpS, Finset.mem_univ w⟩, hP⟩, rfl⟩, rfl⟩
  rw [hL, Finset.sum_comm, hR]
  refine Finset.sum_le_sum fun v hv => ?_
  calc ∑ w ∈ C₂, (C₁.filter fun p => P p w v).card
      ≤ ∑ w ∈ C₂, (S₁.filter fun p => P p w v).card :=
        Finset.sum_le_sum fun w hw => Finset.card_le_card fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpC, hP⟩
          exact Finset.mem_filter.mpr ⟨hSub1 p w v hpC hw hv hP, hP⟩
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin n × Fin n)), (S₁.filter fun p => P p w v).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ C₂)

/-- Helper: rewrite `∑ v ∈ B, band3CollinearPairs RB2 v C₁ {w}` into a single sum over `(C₁ ×ˢ B).filter ...`
    with `rInfVec (primVec (v - w)) > RB2`. -/
lemma sum_band3CollinearPairs_singleton_eq_filter_card {n : ℕ} (RB2 : ℕ) (C₁ B : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    (∑ v ∈ B, (band3CollinearPairs RB2 v C₁ {w} : ℝ)) =
      (((C₁ ×ˢ B).filter fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))).card : ℝ) := by
  have hNat : (∑ v ∈ B, band3CollinearPairs RB2 v C₁ {w}) =
      ((C₁ ×ˢ B).filter fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B)
      (fun pv hpv => (Finset.mem_product.mp (Finset.mem_filter.mp hpv).1).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.card_eq_sum_ones]
    unfold band3CollinearPairs
    refine Finset.card_bij (fun pw _ => (pw.1, v)) ?_ ?_ ?_
    · intro pw hpw
      rcases Finset.mem_filter.mp hpw with ⟨hProd, h1, h2, h3, hCol, hB3⟩
      rcases Finset.mem_product.mp hProd with ⟨hpC, hwEq⟩
      have hwE : pw.2 = w := Finset.mem_singleton.mp hwEq
      subst hwE
      have hR := rInfVec_primVec_p_sub_v_eq_v_sub_w h1 h2 hCol
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hv⟩,
        h1, h2, h3, hCol, by rwa [← hR]⟩, rfl⟩
    · intro x hx y hy hEq
      have hx2 : x.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hy2 : y.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).2
      have h1 : x.1 = y.1 := (Prod.mk.inj hEq).1
      exact Prod.ext h1 (hx2.trans hy2.symm)
    · intro pv hpv
      rcases Finset.mem_filter.mp hpv with ⟨hF, hvEq⟩
      rcases Finset.mem_filter.mp hF with ⟨hProd, h1, h2, h3, hCol, hB3⟩
      have hpC := (Finset.mem_product.mp hProd).1
      subst hvEq
      have hR := rInfVec_primVec_p_sub_v_eq_v_sub_w h1 h2 hCol
      exact ⟨(pv.1, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, Finset.mem_singleton_self w⟩,
        h1, h2, h3, hCol, by rwa [hR]⟩, Prod.ext rfl rfl⟩
  exact_mod_cast hNat

/-- Helper: `∑ w ∈ B₂, ∑ v ∈ B₃, band3CollinearPairs RB2 v C₁ {w} = ∑ v ∈ B₃, band3CollinearPairs RB2 v C₁ B₂`. -/
lemma sum_w_band3CollinearPairs_singleton_eq {n : ℕ} (RB2 : ℕ) (C₁ B₂ B₃ : Finset (Fin n × Fin n)) :
    (∑ w ∈ B₂, ∑ v ∈ B₃, (band3CollinearPairs RB2 v C₁ {w} : ℝ)) =
      ∑ v ∈ B₃, (band3CollinearPairs RB2 v C₁ B₂ : ℝ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  norm_cast
  unfold band3CollinearPairs
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B₂)
    (fun pw hpw => (Finset.mem_product.mp (Finset.mem_filter.mp hpw).1).2)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.card_eq_sum_ones]
  refine Finset.card_bij (fun pw _ => pw) ?_ ?_ ?_
  · intro pw hpw
    rcases Finset.mem_filter.mp hpw with ⟨hProd, hP⟩
    rcases Finset.mem_product.mp hProd with ⟨hpC, hwEq⟩
    have hwE : pw.2 = w := Finset.mem_singleton.mp hwEq
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hwE ▸ hw⟩, hP⟩, hwE⟩
  · intro _ _ _ _ h; exact h
  · intro pw hpw
    rcases Finset.mem_filter.mp hpw with ⟨hF, hwE⟩
    rcases Finset.mem_filter.mp hF with ⟨hProd, hP⟩
    exact ⟨pw, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hProd).1,
      Finset.mem_singleton.mpr hwE⟩, hP⟩, rfl⟩

/-- Helper: `q`-collar implication: if `Δ₀ > R_disk + 2 * L_m`, `|(k₃ * R_cut : ℤ) - Δ₀| ≤ 2 * L_m`,
    and `|(k₃ * q : ℤ) - Δ₀| ≤ 2 * L_m`, then `|(q : ℤ) - (R_cut : ℤ)| ≤ (4 * L_m * R_cut) / R_disk`! -/
lemma q_mem_annulus_of_k3_collar {R_disk L_m R_cut k₃ q n : ℕ}
    (hRD : 1 ≤ R_disk) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hFar0 : R_disk + 2 * L_m < Δ₀)
    (hKCol : Δ₀ ≤ k₃ * R_cut + 2 * L_m ∧ k₃ * R_cut < Δ₀ + 2 * L_m)
    (hDiff : |((k₃ * q : ℕ) : ℤ) - (Δ₀ : ℤ)| ≤ ((2 * L_m : ℕ) : ℤ)) :
    let δ := (4 * L_m * R_cut) / R_disk
    max 1 (R_cut - δ) ≤ q ∧ q ≤ min n (R_cut + δ) := by
  intro δ
  have hDiff1 := (abs_le.mp hDiff).1; have hDiff2 := (abs_le.mp hDiff).2
  have hKD : k₃ * ((q : ℤ) - (R_cut : ℤ)).natAbs ≤ 4 * L_m := by
    have hZ : |((k₃ : ℤ) * ((q : ℤ) - (R_cut : ℤ)))| ≤ ((4 * L_m : ℕ) : ℤ) := by
      have hEq : (k₃ : ℤ) * ((q : ℤ) - (R_cut : ℤ)) =
          (((k₃ * q : ℕ) : ℤ) - (Δ₀ : ℤ)) + ((Δ₀ : ℤ) - ((k₃ * R_cut : ℕ) : ℤ)) := by push_cast; ring
      rw [hEq]
      have h1 : |(Δ₀ : ℤ) - ((k₃ * R_cut : ℕ) : ℤ)| ≤ ((2 * L_m : ℕ) : ℤ) := by
        refine abs_le.mpr ⟨?_, ?_⟩ <;> (push_cast; omega)
      have hTri := abs_add_le (((k₃ * q : ℕ) : ℤ) - (Δ₀ : ℤ)) ((Δ₀ : ℤ) - ((k₃ * R_cut : ℕ) : ℤ))
      push_cast at hDiff h1 hTri ⊢; linarith
    rw [abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_natCast] at hZ
    exact_mod_cast hZ
  have hKR : R_disk < k₃ * R_cut := by omega
  have hAbsLe : ((q : ℤ) - (R_cut : ℤ)).natAbs ≤ δ := by
    dsimp only [δ]
    refine (Nat.le_div_iff_mul_le hRD).mpr ?_
    have h1 : ((q : ℤ) - (R_cut : ℤ)).natAbs * R_disk ≤ ((q : ℤ) - (R_cut : ℤ)).natAbs * (k₃ * R_cut) :=
      Nat.mul_le_mul_left _ hKR.le
    have h2 : ((q : ℤ) - (R_cut : ℤ)).natAbs * (k₃ * R_cut) = (k₃ * ((q : ℤ) - (R_cut : ℤ)).natAbs) * R_cut := by ring
    have h3 : (k₃ * ((q : ℤ) - (R_cut : ℤ)).natAbs) * R_cut ≤ (4 * L_m) * R_cut :=
      Nat.mul_le_mul_right _ hKD
    omega
  exact ⟨max_le hq1 (by omega), le_min hqn (by omega)⟩

/-- Shared helper: sum of near-disk triples over `w ∈ C₂` is `≤ egloNearDiskErr`. -/
private lemma sum_errNear_C2_le {n RB2 m R_disk : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2)
    (C₁ C₂ B : Finset (Fin n × Fin n)) :
    let R_near : ℕ := min n (R_disk + 4 * (n / m + 1))
    (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near).card : ℝ)) ≤
      egloNearDiskErr n m R_disk B.card := by
  intro R_near
  have hSwapRaw := sum_card_C1B_le_sum_card_S1_univ_B C₁ C₂ B Finset.univ
    (fun p w v => v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near)
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
  have hSwap :
      (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
        rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near).card : ℝ)) ≤
      ∑ v ∈ B, (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        rInfVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) ≤ R_near).card : ℝ) := by
    convert hSwapRaw using 2 <;> (congr 2; ext x; simp only [Finset.mem_filter])
  have hSym : ∀ v ∈ B,
      (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        rInfVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ)) ≤ R_near).card : ℝ) =
      (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ))) ∧
        rInfVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) ≤ R_near).card : ℝ) := fun v _ => by
    congr 1; congr 1; ext pw
    have hNeg : ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) =
        (-((v.1.1 : ℤ) - (pw.2.1.1 : ℤ)), -((v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) := Prod.ext (by ring) (by ring)
    simp only [Finset.mem_filter, hNeg, rInfVec_primVec_neg, rInfVec_neg]
  exact le_trans (le_trans hSwap (le_of_eq (Finset.sum_congr rfl hSym)))
    (band3_near_disk_sum_le hn2 hRB2 (min_le_left _ _) B)

/-- Shared helper: sum of `q`-annulus triples over `w ∈ C₂` is `≤ egloAnnulusErr`. -/
private lemma sum_errAnnulus_C2_le {n m R_disk R_cut : ℕ}
    (C₁ C₂ B : Finset (Fin n × Fin n)) :
    let δ := (4 * (n / m + 1) * R_cut) / R_disk
    let R_lo := max 1 (R_cut - δ)
    let R_hi := min n (R_cut + δ)
    (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      R_lo ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi).card : ℝ)) ≤
      egloAnnulusErr n m R_disk R_cut B.card := by
  intro δ R_lo R_hi
  have hSwapRaw := sum_card_C1B_le_sum_card_S1_univ_B C₁ C₂ B Finset.univ
    (fun p w v => v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
      R_lo ≤ rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi)
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
  have hSwap :
      (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        R_lo ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
        rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi).card : ℝ)) ≤
      ∑ v ∈ B, (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        R_lo ≤ rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ≤ R_hi).card : ℝ) := by
    convert hSwapRaw using 2 <;> (congr 2; ext x; simp only [Finset.mem_filter])
  have hAnn := band3_q_annulus_sum_le (R_lo := R_lo) (R_hi := R_hi) (le_max_left 1 _) (min_le_left n _) B
  exact le_trans hSwap hAnn

/-- Shared helper: sum of `∂C₁`-collar triples over `w ∈ C₂` is `≤ egloCollarStripErr`. -/
private lemma sum_errCol_C2_le {n R0 M_dir RB2 m R_disk : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (c₁ : PaperRefinedCell R0) (C₁ C₂ B : Finset (Fin n × Fin n)) :
    let hn : 0 < n := by omega
    let L_col : ℕ := (1 + 2 * (n / R_disk + 1)) * (n / m + 1)
    let hB1 := paperRefinedCellPts_eq_linearBands hn hM c₁
    let col1 := linearStrip n 1 0 (hB1.choose : ℤ) (2 * L_col) ∪
        linearStrip n 1 0 (hB1.choose_spec.choose : ℤ) (2 * L_col) ∪
        linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose : ℤ) (2 * L_col) ∪
        linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose_spec.choose : ℤ) (2 * L_col) ∪
        (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
          let bi := hB1.choose_spec.choose_spec.choose_spec.choose_spec.choose i
          linearStrip n bi.α bi.β bi.lo (2 * L_col) ∪ linearStrip n bi.α bi.β bi.hi (2 * L_col))
    (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      pv.1 ∈ col1).card : ℝ)) ≤
      egloCollarStripErr n R0 RB2 m R_disk B.card := by
  intro hn L_col hB1 col1
  set m_col : ℕ := max 1 (n / max 1 (2 * L_col))
  have hSwapRaw := sum_card_C1B_le_sum_card_S1_univ_B C₁ C₂ B col1
    (fun p w v => v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ∧ p ∈ col1)
    (fun _ _ _ _ _ _ h => h.2.2.2.2.2)
  have hSwap :
      (∑ w ∈ C₂, (((C₁ ×ˢ B).filter fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
        pv.1 ∈ col1).card : ℝ)) ≤
      ∑ v ∈ B, (((col1 ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun pw =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        pw.1 ∈ col1).card : ℝ) := by
    convert hSwapRaw using 2 <;> (congr 2; ext x; simp only [Finset.mem_filter])
  have hPerV : ∀ v ∈ B,
      (((col1 ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun pw =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
        pw.1 ∈ col1).card : ℝ) ≤ (band3CollinearPairs RB2 v col1 Finset.univ : ℝ) := fun v _ => by
    have hNat :
        ((col1 ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun pw =>
          v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
          RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (pw.2.1.1 : ℤ), (v.2.1 : ℤ) - (pw.2.2.1 : ℤ))) ∧
          pw.1 ∈ col1).card ≤ band3CollinearPairs RB2 v col1 Finset.univ := by
      unfold band3CollinearPairs
      refine Finset.card_le_card fun pw hpw => ?_
      rcases Finset.mem_filter.mp hpw with ⟨hProd, h1, h2, h3, hCol, hB3, _⟩
      have hR := rInfVec_primVec_p_sub_v_eq_v_sub_w h1 h2 hCol
      exact Finset.mem_filter.mpr ⟨hProd, h1, h2, h3, hCol, by rw [hR]; exact hB3⟩
    exact_mod_cast hNat
  have hmCol1 : 1 ≤ m_col := le_max_left 1 _
  have hmColN : m_col ≤ n := max_le (by omega) (Nat.div_le_self n _)
  have hBd : (∑ v ∈ B, (band3CollinearPairs RB2 v col1 Finset.univ : ℝ)) ≤
      egloCollarStripErr n R0 RB2 m R_disk B.card := by
    calc ∑ v ∈ B, (band3CollinearPairs RB2 v col1 Finset.univ : ℝ)
        ≤ ∑ _v ∈ B, ((4 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
            (20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (m_col : ℝ) +
             100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (m_col : ℝ) * (1 + Real.log (n : ℝ)) +
             300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / Real.sqrt (m_col : ℝ) +
             36 * ((n : ℝ) ^ 2) / (RB2 : ℝ))) :=
          Finset.sum_le_sum fun v _ => band3CollinearPairs_cellCollar_le (L := L_col) hn2 hM hRB2 hmCol1 hmColN c₁ v
      _ = egloCollarStripErr n R0 RB2 m R_disk B.card := by
          rw [Finset.sum_const, nsmul_eq_mul]; unfold egloCollarStripErr; ring
  exact le_trans hSwap (le_trans (Finset.sum_le_sum hPerV) hBd)

set_option maxHeartbeats 1200000 in
/-- **EXACT FINITE-`n` UNWEIGHTED COORDINATE-2 `L¹` OSCILLATION (`egloT2_L1_osc_le`)**:
    Purely discrete, zero-integral bound valid for EVERY `n ≥ 2`, `0 < M_dir`, `1 ≤ RB2 ≤ n`,
    `1 ≤ m ≤ n`, `1 ≤ R_disk ≤ n`, `1 ≤ D_cut ≤ n`, macro cells `c₁, c₂`, and micro-subcell `B₃`! -/
theorem egloT2_L1_osc_le {n R0 M_dir RB2 m R_disk D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (_hRB2n : RB2 ≤ n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (_hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    (∑ ij : Fin m × Fin m,
      ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
        |(∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ)) -
         egloT2 hn R0 M_dir RB2 hm1 c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut 1 +
      2 * (egloNearDiskErr n m R_disk B3c +
           egloAnnulusErr n m R_disk RB2 B3c +
           egloCollarStripErr n R0 RB2 m R_disk B3c) := by
  intro hn B3c
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm1 B₃
  set L_m : ℕ := n / m + 1
  set K_rat : ℕ := n / R_disk + 1
  set L_col : ℕ := (1 + 2 * K_rat) * L_m
  set m_col : ℕ := max 1 (n / max 1 (2 * L_col))
  set δ_RB2 : ℕ := (4 * L_m * RB2) / R_disk
  set R_lo1 : ℕ := max 1 (RB2 - δ_RB2)
  set R_hi1 : ℕ := min n (RB2 + δ_RB2)
  set R_near : ℕ := min n (R_disk + 4 * L_m)
  -- Collar of `c₁` of width `2 * L_col`
  let hB1 := paperRefinedCellPts_eq_linearBands hn hM c₁
  let col1 := linearStrip n 1 0 (hB1.choose : ℤ) (2 * L_col) ∪
      linearStrip n 1 0 (hB1.choose_spec.choose : ℤ) (2 * L_col) ∪
      linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose : ℤ) (2 * L_col) ∪
      linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose_spec.choose : ℤ) (2 * L_col) ∪
      (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
        let bi := hB1.choose_spec.choose_spec.choose_spec.choose_spec.choose i
        linearStrip n bi.α bi.β bi.lo (2 * L_col) ∪ linearStrip n bi.α bi.β bi.hi (2 * L_col))
  -- Full-square `H = D + 2` representation of `B`!
  obtain ⟨u₀, v₀B, L₁, L₂, bandsB, _, _, _, hL1Hi, _, hL2Hi, hLPos, hNDivLe, hBIff⟩ :=
    microSubCellPts_eq_fullSquare_linearBands hn hM hm1 hmn B₃
  set L_B : ℕ := max L₁ L₂
  have hLLe : L_B ≤ L_m := max_le hL1Hi hL2Hi
  -- Define pointwise total count `fTot w` and global pointwise error envelopes on `w ∈ C₂`:
  let fTot : (Fin n × Fin n) → ℝ := fun w =>
    ∑ v ∈ B, (band3CollinearPairs RB2 v C₁ {w} : ℝ)
  let errNear : (Fin n × Fin n) → ℝ := fun w =>
    (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near).card : ℝ)
  let errRB2 : (Fin n × Fin n) → ℝ := fun w =>
    (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      R_lo1 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi1).card : ℝ)
  let errCol : (Fin n × Fin n) → ℝ := fun w =>
    (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      pv.1 ∈ col1).card : ℝ)
  set M_mob : ℝ := 2 * (K_rat : ℝ) * (
    2 * ((2 + 10 * (Fintype.card (PaperBand1DirIdx R0) + 2) : ℕ) : ℝ) *
      ((1 : ℝ) * ((n / RB2 : ℕ) : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
       ((1 : ℝ) ^ 2) * (((n / RB2 : ℕ) : ℝ) ^ 2) * (D_cut : ℝ)) +
    8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) +
    32 * (m : ℝ) * ((n / RB2 : ℕ) : ℝ) * (L_m : ℝ) +
    64 * ((m : ℝ) ^ 2) * (((n / RB2 : ℕ) : ℝ) ^ 2))
  have hMmobNN : 0 ≤ M_mob := by
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp only [M_mob]; positivity
  -- Case split on whether `B` is empty!
  by_cases hBEmp : B.Nonempty
  · rcases hBEmp with ⟨v₀, hv₀⟩
    -- Per-micro-cell bound for each `ij : Fin m × Fin m`!
    have hPerCell : ∀ ij : Fin m × Fin m,
        let B₂ : MicroSubCell R0 m := ⟨c₂, ij.1, ij.2⟩
        let S₂ := microSubCellPts hn R0 M_dir hm1 B₂
        (∑ w ∈ S₂, |fTot w - egloT2 hn R0 M_dir RB2 hm1 c₁ B₂ B₃|) ≤
          (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, (errNear w + errRB2 w + errCol w) := by
      intro ij B₂ S₂
      -- Rewrite `egloT2` as the exact `S₂`-average of `fTot`!
      have hAvgEq : egloT2 hn R0 M_dir RB2 hm1 c₁ B₂ B₃ =
          if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, fTot y) / (S₂.card : ℝ) := by
        unfold egloT2
        change (if (S₂.card : ℝ) = 0 then 0 else (∑ v ∈ B, (band3CollinearPairs RB2 v C₁ S₂ : ℝ)) / (S₂.card : ℝ)) = _
        rw [← sum_w_band3CollinearPairs_singleton_eq RB2 C₁ S₂ B]
      rw [hAvgEq]
      by_cases hS2 : S₂.Nonempty
      · rcases hS2 with ⟨w₀, hw₀⟩
        set Δ₀ : ℕ := rInfVec ((v₀.1.1 : ℤ) - (w₀.1.1 : ℤ), (v₀.2.1 : ℤ) - (w₀.2.1 : ℤ))
        by_cases hFar0 : R_disk + 2 * L_m < Δ₀
        · -- **FAR-DISK MICRO-CELL**: decompose by `(k₁, k₃) ∈ egloPairSet` into interior low-`k₃` (`fMain`) + `fErr`!
          let GoodK := (egloPairSet n RB2 R_disk).filter fun kk =>
            kk.2 * RB2 + 2 * L_m < Δ₀ ∧ egloIsInteriorC1 hn R0 M_dir hm1 c₁ B₂ B₃ kk.1 kk.2
          let fMain : (Fin n × Fin n) → ℝ := fun w =>
            ∑ kk ∈ GoodK,
              (((gridSubPts B kk.2 ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter fun v =>
                IsPrimitiveVec (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (kk.2 : ℤ),
                  ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (kk.2 : ℤ))).card : ℝ)
          let fErr : (Fin n × Fin n) → ℝ := fun w => fTot w - fMain w
          -- Step A: `|fMain w - fMain w'| ≤ M_mob` for all `w, w' ∈ S₂`!
          have hMainOsc : ∀ w ∈ S₂, ∀ w' ∈ S₂, |fMain w - fMain w'| ≤ M_mob := fun w hw w' hw' => by
            have hwNot : w ∉ B := fun hwB => by
              have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hwB hv₀
              have h0 : rInfVec ((w.1.1 : ℤ) - (w.1.1 : ℤ), (w.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by simp [rInfVec]
              rw [h0] at hDiff
              have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
            have hw'Not : w' ∉ B := fun hw'B => by
              have hDiff := rInfVec_diff_micro_le hn hm1 hw' hw₀ hw'B hv₀
              have h0 : rInfVec ((w'.1.1 : ℤ) - (w'.1.1 : ℤ), (w'.2.1 : ℤ) - (w'.2.1 : ℤ)) = 0 := by simp [rInfVec]
              rw [h0] at hDiff
              have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
            dsimp only [fMain]
            rw [← Finset.sum_sub_distrib]
            calc |∑ kk ∈ GoodK, _|
                ≤ ∑ kk ∈ GoodK, |_ - _| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ kk ∈ GoodK,
                    (2 * ((2 + 10 * (Fintype.card (PaperBand1DirIdx R0) + 2) : ℕ) : ℝ) *
                        ((1 : ℝ) * ((L_B : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) + ((1 : ℝ) ^ 2) * (D_cut : ℝ)) +
                      8 * (((L_B : ℝ) / (kk.2 : ℝ)) ^ 2) / (D_cut : ℝ) +
                      16 * ((n / L_B + 1 : ℕ) : ℝ) * ((L_B : ℝ) / (kk.2 : ℝ)) +
                      16 * (((n / L_B + 1 : ℕ) : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum fun kk hkk => ?_
                  have hkPair := (Finset.mem_filter.mp hkk).1
                  have hk3Pos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                  have hMob := mobius_periodic_box_diff_le hn2 hk3Pos one_pos hDc1 hDcn
                    bandsB B hBIff hLPos (0, 0) false w w' hwNot hw'Not
                  dsimp only at hMob
                  have hFilterEq : ∀ u : Fin n × Fin n,
                      ((gridSubPts B kk.2 ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
                        IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ),
                          ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ)) ∧
                        (false = true → ((1 : ℕ) : ℤ) ∣ (0 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ)) +
                          0 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ))))) =
                      (gridSubPts B kk.2 ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
                        IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ),
                          ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ)) := fun u => by
                    ext v; simp
                  rw [hFilterEq w, hFilterEq w'] at hMob
                  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                  have hTermNN : 0 ≤ ((2 + 10 * (Fintype.card (PaperBand1DirIdx R0) + 2) : ℕ) : ℝ) *
                      ((1 : ℝ) * ((L_B : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) + ((1 : ℝ) ^ 2) * (D_cut : ℝ)) := by
                    positivity
                  have hCast1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
                  rw [hCast1] at hMob
                  change _ ≤ _ at hMob
                  linarith
              _ ≤ ∑ kk ∈ egloPairSet n RB2 R_disk, _ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                    positivity
              _ ≤ M_mob := by
                  have hS := eglo_mobius_pairSet_sum_le (R_disk := R_disk)
                    (H := Fintype.card (PaperBand1DirIdx R0) + 2)
                    (D₀ := 1) (D_cut := D_cut) hn2 hRB2 L_B hLLe hNDivLe
                  simpa only [Nat.cast_one] using hS
          -- Step B: For every `w ∈ S₂`, `0 ≤ fErr w ≤ errRB2 w + errCol w`!
          have hErrBound : ∀ w ∈ S₂, |fErr w| ≤ errNear w + errRB2 w + errCol w := fun w hw => by
            let Fw := (C₁ ×ˢ B).filter fun pv =>
              pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
              RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))
            have hTotEq : fTot w = (Fw.card : ℝ) := sum_band3CollinearPairs_singleton_eq_filter_card RB2 C₁ B w
            let paramOf : (Fin n × Fin n) × (Fin n × Fin n) → ℤ × ℕ := fun pv =>
              let dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
              let e := primVec dv
              (Int.gcdA e.1 e.2 * ((pv.1.1.1 : ℤ) - (w.1.1 : ℤ)) +
               Int.gcdB e.1 e.2 * ((pv.1.2.1 : ℤ) - (w.2.1 : ℤ)), gcdVec dv)
            have hMapP : ∀ pv ∈ Fw, paramOf pv ∈ egloPairSet n RB2 R_disk := fun pv hpv => by
              rcases Finset.mem_filter.mp hpv with ⟨hProd, h1, h2, h3, hCol, hB3⟩
              have hvB := (Finset.mem_product.mp hProd).2
              have hFarV : R_disk < rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) := by
                have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
              exact (eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV).1
            -- Show `fMain w = ((Fw.filter fun pv => paramOf pv ∈ GoodK).card : ℝ)`!
            have hMainEq : fMain w = ((Fw.filter fun pv => paramOf pv ∈ GoodK).card : ℝ) := by
              have hFib : (Fw.filter fun pv => paramOf pv ∈ GoodK).card =
                  ∑ kk ∈ GoodK, (Fw.filter fun pv => paramOf pv = kk).card := by
                rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := paramOf) (t := GoodK)
                  (fun pv hpv => (Finset.mem_filter.mp hpv).2)]
                refine Finset.sum_congr rfl fun kk hkk => ?_
                rw [← Finset.card_eq_sum_ones]; congr 1; ext pv
                simp only [Finset.mem_filter]; constructor
                · rintro ⟨⟨hF, _⟩, hEq⟩; exact ⟨hF, hEq⟩
                · rintro ⟨hF, hEq⟩; exact ⟨⟨hF, hEq ▸ hkk⟩, hEq⟩
              rw [hFib, Nat.cast_sum]
              refine Finset.sum_congr rfl fun kk hkk => ?_
              rcases Finset.mem_filter.mp hkk with ⟨hkPair, hkLow, hkInt⟩
              have hEqSet : Fw.filter (fun pv => paramOf pv = kk) =
                  (C₁ ×ˢ B).filter (fun pv =>
                    pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                    gcdVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.2 ∧
                    (pv.1.1.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).1 ∧
                    (pv.1.2.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).2) := by
                ext pv; simp only [Fw, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hProd, h1, h2, h3, hCol, hB3⟩, hEqP⟩
                  have hvB := (Finset.mem_product.mp hProd).2
                  have hFarV : R_disk < rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) := by
                    have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                    have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
                  have hEx := eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV
                  have hEq1 : (paramOf pv).1 = kk.1 := congrArg Prod.fst hEqP
                  have hEq2 : (paramOf pv).2 = kk.2 := congrArg Prod.snd hEqP
                  refine ⟨hProd, h1, h2, h3, hCol, hEq2, ?_, ?_⟩
                  · rw [← hEq1, ← hEq2]; exact hEx.2.2.2.2.2.1
                  · rw [← hEq1, ← hEq2]; exact hEx.2.2.2.2.2.2.1
                · rintro ⟨hProd, h1, h2, h3, hCol, hGcd, hpx, hpy⟩
                  have hvB := (Finset.mem_product.mp hProd).2
                  set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
                  have hdvNe : dv ≠ (0, 0) := fun h0 => h2 (Prod.ext
                    (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
                    (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
                  have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                  have hRdv : rInfVec dv = kk.2 * rInfVec (primVec dv) := by
                    conv_lhs => rw [← mul_primVec_eq dv]
                    rw [hGcd]; unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
                  have hB3 : RB2 < rInfVec (primVec dv) := by
                    have h1' := (abs_le.mp hDiff).1
                    have hGt : kk.2 * RB2 < kk.2 * rInfVec (primVec dv) := by
                      rw [← hRdv]; dsimp only [dv, Δ₀, L_m] at hkLow hDiff h1' ⊢; omega
                    exact Nat.lt_of_mul_lt_mul_left hGt
                  have hFarV : R_disk < rInfVec dv := by
                    have h1' := (abs_le.mp hDiff).1; dsimp only [dv, Δ₀, L_m] at hFar0 hDiff h1' ⊢; omega
                  have hMul := mul_primVec_eq dv; rw [hGcd] at hMul
                  have hDivX : dv.1 / (kk.2 : ℤ) = (primVec dv).1 := by
                    have hx : dv.1 = (kk.2 : ℤ) * (primVec dv).1 := (congrArg Prod.fst hMul).symm
                    have hkPos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                    rw [hx, Int.mul_ediv_cancel_left _ (by omega)]
                  have hDivY : dv.2 / (kk.2 : ℤ) = (primVec dv).2 := by
                    have hy : dv.2 = (kk.2 : ℤ) * (primVec dv).2 := (congrArg Prod.snd hMul).symm
                    have hkPos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                    rw [hy, Int.mul_ediv_cancel_left _ (by omega)]
                  have hpwX : (pv.1.1.1 : ℤ) - (w.1.1 : ℤ) = kk.1 * (primVec dv).1 := by
                    unfold egloPZ at hpx; dsimp only at hpx; change (pv.1.1.1 : ℤ) = (w.1.1 : ℤ) + kk.1 * (dv.1 / (kk.2 : ℤ)) at hpx
                    rw [hDivX] at hpx; linarith
                  have hpwY : (pv.1.2.1 : ℤ) - (w.2.1 : ℤ) = kk.1 * (primVec dv).2 := by
                    unfold egloPZ at hpy; dsimp only at hpy; change (pv.1.2.1 : ℤ) = (w.2.1 : ℤ) + kk.1 * (dv.2 / (kk.2 : ℤ)) at hpy
                    rw [hDivY] at hpy; linarith
                  have hPrimE : IsPrimitiveVec (primVec dv) := isPrimitiveVec_primVec hdvNe
                  have hb := Int.gcd_eq_gcd_ab (primVec dv).1 (primVec dv).2
                  change Int.gcd (primVec dv).1 (primVec dv).2 = 1 at hPrimE; rw [hPrimE] at hb; norm_num at hb
                  have hk1Eq : (paramOf pv).1 = kk.1 := by
                    change (primVec dv).1.gcdA (primVec dv).2 * ((pv.1.1.1 : ℤ) - (w.1.1 : ℤ)) +
                      (primVec dv).1.gcdB (primVec dv).2 * ((pv.1.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.1
                    rw [hpwX, hpwY]; linear_combination -kk.1 * hb
                  exact ⟨⟨hProd, h1, h2, h3, hCol, hB3⟩, Prod.ext hk1Eq hGcd⟩
              have hBij := eglo_interior_fiber_sum_eq (RB2 := RB2) (R_disk := R_disk)
                hn hm1 hRD1 c₁ B₂ B₃ hw₀ hv₀ hFar0 hkPair hkInt (fun _ => True) (fun _ => (1 : ℝ)) hw
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one, and_true] at hBij
              rw [hEqSet]; exact hBij.symm
            -- Now `fErr w = ((Fw.filter fun pv => paramOf pv ∉ GoodK).card : ℝ)`!
            have hErrEq : fErr w = ((Fw.filter fun pv => paramOf pv ∉ GoodK).card : ℝ) := by
              dsimp only [fErr]; rw [hTotEq, hMainEq]
              have hPart := Finset.sum_filter_add_sum_filter_not Fw (fun pv => paramOf pv ∈ GoodK) (fun _ => (1 : ℝ))
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hPart
              linarith
            rw [hErrEq, abs_of_nonneg (Nat.cast_nonneg _)]
            have hSubErr : (Fw.filter fun pv => paramOf pv ∉ GoodK).card ≤
                ((C₁ ×ˢ B).filter fun pv =>
                  pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                  R_lo1 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                  rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi1).card +
                ((C₁ ×ˢ B).filter fun pv =>
                  pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                  RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                  pv.1 ∈ col1).card := by
              refine le_trans (Finset.card_le_card (s := Fw.filter fun pv => paramOf pv ∉ GoodK)
                (t := ((C₁ ×ˢ B).filter fun pv =>
                    pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                    R_lo1 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                    rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi1) ∪
                  ((C₁ ×ˢ B).filter fun pv =>
                    pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                    RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                    pv.1 ∈ col1)) ?_) (Finset.card_union_le _ _)
              intro pv hpv
              rcases Finset.mem_filter.mp hpv with ⟨hFw, hNotG⟩
              have hkk := hMapP pv hFw
              rcases Finset.mem_filter.mp hFw with ⟨hProd, h1, h2, h3, hCol, hB3⟩
              rcases Finset.mem_product.mp hProd with ⟨hpC1, hvB⟩
              set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
              have hFarV : R_disk < rInfVec dv := by
                have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                have := (abs_le.mp hDiff).1; dsimp only [dv, Δ₀, L_m] at hFar0 hDiff this ⊢; omega
              have hEx := eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV
              by_cases hLow : (paramOf pv).2 * RB2 + 2 * L_m < Δ₀
              · -- Must fail `egloIsInteriorC1`, so `pv.1 ∈ col1`!
                have hNotInt : ¬ egloIsInteriorC1 hn R0 M_dir hm1 c₁ B₂ B₃ (paramOf pv).1 (paramOf pv).2 := fun hI =>
                  hNotG (Finset.mem_filter.mpr ⟨hkk, hLow, hI⟩)
                have hMemCol := eglo_noninterior_mem_collar hn hM hm1 c₁ B₂ B₃ hkk hNotInt
                  hw hpC1 hvB hEx.2.2.1 hEx.2.2.2.1 hEx.2.2.2.2.2.1 hEx.2.2.2.2.2.2.1
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hProd, h1, h2, h3, hCol, hB3, hMemCol⟩)
              · -- Must lie in the `RB2`-collar (`q ∈ [R_lo1, R_hi1]`)!
                have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                have hRdv : rInfVec dv = (paramOf pv).2 * rInfVec (primVec dv) := by
                  conv_lhs => rw [← mul_primVec_eq dv]
                  unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]; rfl
                dsimp only [dv] at hRdv; rw [hRdv] at hDiff
                have hKHi : (paramOf pv).2 * RB2 < Δ₀ + 2 * L_m := by
                  have h2' := (abs_le.mp hDiff).2
                  have hLt : (paramOf pv).2 * RB2 < (paramOf pv).2 * rInfVec (primVec dv) :=
                    Nat.mul_lt_mul_of_pos_left hB3 hEx.2.1
                  dsimp only [dv] at hLt
                  dsimp only [Δ₀, L_m] at hDiff h2' ⊢; omega
                have hqn : rInfVec (primVec dv) ≤ n := by
                  have hRLe : rInfVec dv ≤ n := by unfold rInfVec; dsimp only [dv]; omega
                  nlinarith [hEx.2.1]
                have hAnn := q_mem_annulus_of_k3_collar (R_disk := R_disk) (L_m := L_m) (R_cut := RB2)
                  hRD1 (by omega : 1 ≤ rInfVec (primVec dv)) hqn hFar0 ⟨by omega, hKHi⟩ hDiff
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hProd, h1, h2, h3, hCol, hAnn.1, hAnn.2⟩)
            have hCast : ((Fw.filter fun pv => paramOf pv ∉ GoodK).card : ℝ) ≤ errRB2 w + errCol w := by
              dsimp only [errRB2, errCol]; exact_mod_cast hSubErr
            have hNearNN : 0 ≤ errNear w := Nat.cast_nonneg _
            linarith
          -- Step C: Split `|fTot - avg fTot| ≤ |fMain - avg fMain| + |fErr - avg fErr|`!
          have hS2Pos : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w₀, hw₀⟩)
          have hSplit : ∀ w ∈ S₂,
              |fTot w - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, fTot y) / (S₂.card : ℝ))| ≤
              |fMain w - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, fMain y) / (S₂.card : ℝ))| +
              |fErr w - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, fErr y) / (S₂.card : ℝ))| := fun w _ => by
            simp only [hS2Pos.ne', ↓reduceIte]
            have hEq : fTot w - (∑ y ∈ S₂, fTot y) / (S₂.card : ℝ) =
                (fMain w - (∑ y ∈ S₂, fMain y) / (S₂.card : ℝ)) +
                (fErr w - (∑ y ∈ S₂, fErr y) / (S₂.card : ℝ)) := by
              have hSum : ∑ y ∈ S₂, fTot y = (∑ y ∈ S₂, fMain y) + (∑ y ∈ S₂, fErr y) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ => by dsimp only [fErr]; ring
              rw [hSum, add_div]; dsimp only [fErr]; ring
            rw [hEq]; exact abs_add_le _ _
          calc ∑ w ∈ S₂, |fTot w - _|
              ≤ ∑ w ∈ S₂, (|fMain w - _| + |fErr w - _|) := Finset.sum_le_sum hSplit
            _ = (∑ w ∈ S₂, |fMain w - _|) + (∑ w ∈ S₂, |fErr w - _|) := Finset.sum_add_distrib
            _ ≤ (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, |fErr w| :=
                add_le_add (sum_abs_sub_avg_le_card_mul_osc S₂ fMain hMmobNN hMainOsc)
                  (sum_abs_sub_avg_le_two_sum_abs S₂ fErr)
            _ ≤ (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, (errNear w + errRB2 w + errCol w) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hErrBound) (by norm_num : (0 : ℝ) ≤ 2))
        · -- **NEAR-DISK MICRO-CELL**: every `(w, v) ∈ S₂ × B` has `rInfVec (v - w) ≤ R_near`!
          have hNear : ∀ w ∈ S₂, |fTot w| ≤ errNear w + errRB2 w + errCol w := fun w hw => by
            have hTotEq : fTot w = (((C₁ ×ˢ B).filter fun pv =>
                pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))).card : ℝ) :=
              sum_band3CollinearPairs_singleton_eq_filter_card RB2 C₁ B w
            rw [hTotEq, abs_of_nonneg (Nat.cast_nonneg _)]
            have hSub : ((C₁ ×ˢ B).filter fun pv =>
                pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))) ⊆
                ((C₁ ×ˢ B).filter fun pv =>
                pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near) := by
              intro pv hpv
              rcases Finset.mem_filter.mp hpv with ⟨hProd, h1, h2, h3, hCol, hB3⟩
              have hvB := (Finset.mem_product.mp hProd).2
              have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
              have h2' := (abs_le.mp hDiff).2
              have hRLeN : rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ n := by
                unfold rInfVec; omega
              have hRLeNear : rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near := by
                dsimp only [R_near, Δ₀, L_m] at hFar0 hDiff h2' ⊢; exact le_min hRLeN (by omega)
              exact Finset.mem_filter.mpr ⟨hProd, h1, h2, h3, hCol, hB3, hRLeNear⟩
            have hCardLe : (((C₁ ×ˢ B).filter fun pv =>
                pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))).card : ℝ) ≤ errNear w := by
              dsimp only [errNear]; exact_mod_cast Finset.card_le_card hSub
            have hNN1 : 0 ≤ errRB2 w := Nat.cast_nonneg _
            have hNN2 : 0 ≤ errCol w := Nat.cast_nonneg _
            linarith
          calc ∑ w ∈ S₂, |fTot w - _|
              ≤ 2 * ∑ w ∈ S₂, |fTot w| := sum_abs_sub_avg_le_two_sum_abs S₂ fTot
            _ ≤ 2 * ∑ w ∈ S₂, (errNear w + errRB2 w + errCol w) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hNear) (by norm_num)
            _ ≤ (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, (errNear w + errRB2 w + errCol w) := by
                have : 0 ≤ (S₂.card : ℝ) * M_mob := mul_nonneg (Nat.cast_nonneg _) hMmobNN
                linarith
      · have hEmp : S₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS2
        rw [hEmp]; simp
    -- Now sum `hPerCell` over `ij : Fin m × Fin m` using `sum_microSubCellPts_eq_cell`!
    have hSumCard : (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
        ((n : ℝ) ^ 2) := by
      have h1 : (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
          (C₂.card : ℝ) := by
        have hEq := sum_microSubCellPts_eq_cell hn R0 M_dir hm1 c₂ (fun _ => (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hEq; exact hEq
      rw [h1]
      have hLe : C₂.card ≤ n * n := by
        calc C₂.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast (by simpa [sq] using hLe : C₂.card ≤ n ^ 2)
    have hSumNear : (∑ w ∈ C₂, errNear w) ≤ egloNearDiskErr n m R_disk B3c :=
      sum_errNear_C2_le hn2 hRB2 C₁ C₂ B
    have hSumRB2 : (∑ w ∈ C₂, errRB2 w) ≤ egloAnnulusErr n m R_disk RB2 B3c :=
      sum_errAnnulus_C2_le (m := m) (R_disk := R_disk) (R_cut := RB2) C₁ C₂ B
    have hSumCol : (∑ w ∈ C₂, errCol w) ≤ egloCollarStripErr n R0 RB2 m R_disk B3c :=
      sum_errCol_C2_le hn2 hM hRB2 c₁ C₁ C₂ B
    calc ∑ ij : Fin m × Fin m, ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
            |fTot w - egloT2 hn R0 M_dir RB2 hm1 c₁ ⟨c₂, ij.1, ij.2⟩ B₃|
        ≤ ∑ ij : Fin m × Fin m,
            (((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ) * M_mob +
             2 * ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, (errNear w + errRB2 w + errCol w)) :=
          Finset.sum_le_sum fun ij _ => hPerCell ij
      _ = (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) * M_mob +
          2 * ∑ w ∈ C₂, (errNear w + errRB2 w + errCol w) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              sum_microSubCellPts_eq_cell hn R0 M_dir hm1 c₂]
      _ ≤ ((n : ℝ) ^ 2) * M_mob + 2 * (egloNearDiskErr n m R_disk B3c +
            egloAnnulusErr n m R_disk RB2 B3c + egloCollarStripErr n R0 RB2 m R_disk B3c) := by
          have hSumErr : ∑ w ∈ C₂, (errNear w + errRB2 w + errCol w) =
              (∑ w ∈ C₂, errNear w) + (∑ w ∈ C₂, errRB2 w) + (∑ w ∈ C₂, errCol w) := by
            simp only [Finset.sum_add_distrib]
          rw [hSumErr]
          have h1 := mul_le_mul_of_nonneg_right hSumCard hMmobNN
          linarith
      _ = egloMobiusErr n R0 RB2 m R_disk D_cut 1 +
          2 * (egloNearDiskErr n m R_disk B3c + egloAnnulusErr n m R_disk RB2 B3c +
               egloCollarStripErr n R0 RB2 m R_disk B3c) := by
          unfold egloMobiusErr; dsimp only [M_mob, L_m, K_rat]; push_cast; ring
  · -- Empty `B`: LHS = 0 ≤ RHS!
    have hEmp : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBEmp
    have hLHS : (∑ ij : Fin m × Fin m,
        ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
          |(∑ v ∈ B, (band3CollinearPairs RB2 v C₁ {w} : ℝ)) -
           egloT2 hn R0 M_dir RB2 hm1 c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) = 0 := by
      refine Finset.sum_eq_zero fun ij _ => Finset.sum_eq_zero fun w _ => ?_
      unfold egloT2; dsimp only
      have hB0 : ∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩) : ℝ) = 0 := by
        change ∑ v ∈ B, _ = 0; rw [hEmp, Finset.sum_empty]
      rw [hB0, hEmp]; simp
    rw [hLHS]
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    unfold egloMobiusErr egloNearDiskErr egloAnnulusErr egloCollarStripErr
    positivity

/-- **EXACT FINITE-`n` UNWEIGHTED COORDINATE-1 `L¹` OSCILLATION (`egloT1_L1_osc_le`)**:
    Immediate corollary of `egloT2_L1_osc_le` by swapping `c₁ ↔ c₂` via `band3CollinearPairs_swap`! -/
theorem egloT1_L1_osc_le {n R0 M_dir RB2 m R_disk D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hRB2n : RB2 ≤ n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    (∑ ij : Fin m × Fin m,
      ∑ p ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₁, ij.1, ij.2⟩,
        |(∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
            (band3CollinearPairs RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) -
         egloT1 hn R0 M_dir RB2 hm1 ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut 1 +
      2 * (egloNearDiskErr n m R_disk B3c +
           egloAnnulusErr n m R_disk RB2 B3c +
           egloCollarStripErr n R0 RB2 m R_disk B3c) := by
  intro hn B3c
  have hSwap : ∀ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm1 ⟨c₁, ij.1, ij.2⟩ c₂ B₃ =
      egloT2 hn R0 M_dir RB2 hm1 c₂ ⟨c₁, ij.1, ij.2⟩ B₃ := fun ij => by
    unfold egloT1 egloT2
    simp_rw [band3CollinearPairs_swap RB2 _ (microSubCellPts hn R0 M_dir hm1 ⟨c₁, ij.1, ij.2⟩)
      (paperRefinedCellPts hn R0 M_dir c₂)]
  have hSwapPt : ∀ p : Fin n × Fin n,
      (∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        (band3CollinearPairs RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
      ∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₂) {p} : ℝ) := fun p =>
    Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairs_swap]
  simp_rw [hSwap, hSwapPt]
  exact egloT2_L1_osc_le hn2 hM hRB2 hRB2n hm1 hmn hRD1 hRDn hDc1 hDcn c₂ c₁ B₃

/-! ### 4. Finite-`n` Character `L¹` Oscillation (`egloT2Hat`, `egloT1Hat`) & Sine `L¹` Cancellation (`egloT2Sin`, `egloT1Sin`) -/

/-- Helper: complex character sum `G w` equals `Cos + I * Sin` at fixed `w`. -/
lemma sum_band3CollinearPairsCos_Sin_eq_complex {n D₀ : ℕ} (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (C₁ B : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    let G : ℂ := ∑ pv ∈ (C₁ ×ˢ B).filter (fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))),
      addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
        ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
    (∑ v ∈ B, band3CollinearPairsCos D₀ a RB2 v C₁ {w} false) = G.re ∧
    (∑ v ∈ B, band3CollinearPairsSin D₀ a RB2 v C₁ {w} false) = G.im := by
  intro G
  have hRe : ∀ pv : (Fin n × Fin n) × (Fin n × Fin n),
      (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
        ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))).re =
      Real.cos (2 * Real.pi *
        (((a.1.1 : ℤ) * ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ)) +
          (a.1.2 : ℤ) * ((pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := fun pv => by
    unfold addChar2D; rw [Complex.exp_ofReal_mul_I_re]; congr 1; push_cast; ring
  have hIm : ∀ pv : (Fin n × Fin n) × (Fin n × Fin n),
      (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
        ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))).im =
      Real.sin (2 * Real.pi *
        (((a.1.1 : ℤ) * ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ)) +
          (a.1.2 : ℤ) * ((pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := fun pv => by
    unfold addChar2D; rw [Complex.exp_ofReal_mul_I_im]; congr 1; push_cast; ring
  have hGen : ∀ (g : (Fin n × Fin n) → ℝ),
      (∑ v ∈ B, ∑ pw ∈ (C₁ ×ˢ ({w} : Finset (Fin n × Fin n))).filter (fun pw =>
          v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
          RB2 < rInfVec (primVec ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)))),
        g v) =
      ∑ pv ∈ (C₁ ×ˢ B).filter (fun pv =>
          pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
          RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))),
        g pv.2 := fun g => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B)
      (fun pv hpv => (Finset.mem_product.mp (Finset.mem_filter.mp hpv).1).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    refine Finset.sum_bij (fun pw _ => (pw.1, v)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro pw hpw
      rcases Finset.mem_filter.mp hpw with ⟨hProd, h1, h2, h3, hCol, hB3⟩
      rcases Finset.mem_product.mp hProd with ⟨hpC, hwEq⟩
      have hwE : pw.2 = w := Finset.mem_singleton.mp hwEq
      subst hwE
      have hR := rInfVec_primVec_p_sub_v_eq_v_sub_w h1 h2 hCol
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hv⟩,
        h1, h2, h3, hCol, by rwa [← hR]⟩, rfl⟩
    · intro x hx y hy hEq
      have hx2 : x.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hy2 : y.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).2
      have h1 : x.1 = y.1 := (Prod.mk.inj hEq).1
      exact Prod.ext h1 (hx2.trans hy2.symm)
    · intro pv hpv
      rcases Finset.mem_filter.mp hpv with ⟨hF, hvEq⟩
      rcases Finset.mem_filter.mp hF with ⟨hProd, h1, h2, h3, hCol, hB3⟩
      have hpC := (Finset.mem_product.mp hProd).1
      subst hvEq
      have hR := rInfVec_primVec_p_sub_v_eq_v_sub_w h1 h2 hCol
      exact ⟨(pv.1, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, Finset.mem_singleton_self w⟩,
        h1, h2, h3, hCol, by rwa [hR]⟩, Prod.ext rfl rfl⟩
  constructor
  · rw [Complex.re_sum]
    simp_rw [hRe]
    unfold band3CollinearPairsCos
    have hEq1 : ∀ v ∈ B,
        (∑ pw ∈ (C₁ ×ˢ ({w} : Finset (Fin n × Fin n))).filter (fun pw =>
            v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
            RB2 < rInfVec (primVec ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)))),
          Real.cos (2 * Real.pi *
            (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - ((if false then pw.1 else pw.2).1.1 : ℤ)) +
              (a.1.2 : ℤ) * ((v.2.1 : ℤ) - ((if false then pw.1 else pw.2).2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) =
        ∑ pw ∈ (C₁ ×ˢ ({w} : Finset (Fin n × Fin n))).filter (fun pw =>
            v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
            RB2 < rInfVec (primVec ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)))),
          Real.cos (2 * Real.pi *
            (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
              (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := fun v _ =>
      Finset.sum_congr rfl fun pw hpw => by
        have hwE : pw.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpw).1).2
        simp only [Bool.false_eq_true, ↓reduceIte, hwE]
    rw [Finset.sum_congr rfl hEq1]
    exact hGen fun v => Real.cos (2 * Real.pi *
      (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))
  · rw [Complex.im_sum]
    simp_rw [hIm]
    unfold band3CollinearPairsSin
    have hEq1 : ∀ v ∈ B,
        (∑ pw ∈ (C₁ ×ˢ ({w} : Finset (Fin n × Fin n))).filter (fun pw =>
            v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
            RB2 < rInfVec (primVec ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)))),
          Real.sin (2 * Real.pi *
            (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - ((if false then pw.1 else pw.2).1.1 : ℤ)) +
              (a.1.2 : ℤ) * ((v.2.1 : ℤ) - ((if false then pw.1 else pw.2).2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) =
        ∑ pw ∈ (C₁ ×ˢ ({w} : Finset (Fin n × Fin n))).filter (fun pw =>
            v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
            RB2 < rInfVec (primVec ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)))),
          Real.sin (2 * Real.pi *
            (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
              (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := fun v _ =>
      Finset.sum_congr rfl fun pw hpw => by
        have hwE : pw.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpw).1).2
        simp only [Bool.false_eq_true, ↓reduceIte, hwE]
    rw [Finset.sum_congr rfl hEq1]
    exact hGen fun v => Real.sin (2 * Real.pi *
      (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))

/-- Helper: `∑ w ∈ B₂, ∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v C₁ {w} false = ∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v C₁ B₂ false`. -/
lemma sum_w_band3CollinearPairsCos_singleton_eq {n D₀ : ℕ} (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (C₁ B₂ B₃ : Finset (Fin n × Fin n)) :
    (∑ w ∈ B₂, ∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v C₁ {w} false) =
      ∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v C₁ B₂ false := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold band3CollinearPairsCos
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B₂)
    (fun pw hpw => (Finset.mem_product.mp (Finset.mem_filter.mp hpw).1).2)]
  refine Finset.sum_congr rfl fun w hw => ?_
  refine Finset.sum_bij (fun pw _ => pw) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro pw hpw
    rcases Finset.mem_filter.mp hpw with ⟨hProd, hP⟩
    rcases Finset.mem_product.mp hProd with ⟨hpC, hwEq⟩
    have hwE : pw.2 = w := Finset.mem_singleton.mp hwEq
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hwE ▸ hw⟩, hP⟩, hwE⟩
  · intro _ _ _ _ h; exact h
  · intro pw hpw
    rcases Finset.mem_filter.mp hpw with ⟨hF, hwE⟩
    rcases Finset.mem_filter.mp hF with ⟨hProd, hP⟩
    exact ⟨pw, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hProd).1,
      Finset.mem_singleton.mpr hwE⟩, hP⟩, rfl⟩

set_option maxHeartbeats 2400000 in
/-- **UNIFIED FINITE-`n` CHARACTER `L¹` OSCILLATION (`Cos`) & FULL SINE `L¹` CANCELLATION (`Sin`)**:
    Proves BOTH `egloT2Hat` micro-cell `L¹` oscillation AND the full `egloT2Sin` `L¹` norm bound
    simultaneously from one unified complex decomposition `G = G_1nr + G_II`! -/
theorem egloT2Hat_and_Sin_L1_le {n R0 M_dir RB2 D₀ m R_disk R_2 D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hRB2R2 : RB2 ≤ R_2) (hR2n : R_2 ≤ n)
    (hD₀ : 0 < D₀) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (_hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    let E_err := egloRange1NonResErr n m D₀ R_2 B3c +
        egloNearDiskErr n m R_disk B3c +
        egloAnnulusErr n m R_disk RB2 B3c +
        egloAnnulusErr n m R_disk R_2 B3c +
        egloCollarStripErr n R0 RB2 m R_disk B3c
    (∑ ij : Fin m × Fin m,
      ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
        |(∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
            band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
         egloT2Hat hn R0 M_dir RB2 D₀ hm1 a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut D₀ + 2 * E_err ∧
    (∑ w ∈ paperRefinedCellPts hn R0 M_dir c₂,
      |∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
          band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut D₀ + E_err := by
  intro hn B3c E_err
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm1 B₃
  set aZ : ℤ × ℤ := ((a.1.1 : ℤ), (a.1.2 : ℤ))
  set L_m : ℕ := n / m + 1
  set K_rat : ℕ := n / R_disk + 1
  set L_col : ℕ := (1 + 2 * K_rat) * L_m
  set m_col : ℕ := max 1 (n / max 1 (2 * L_col))
  set δ_RB2 : ℕ := (4 * L_m * RB2) / R_disk
  set R_lo1 : ℕ := max 1 (RB2 - δ_RB2)
  set R_hi1 : ℕ := min n (RB2 + δ_RB2)
  set δ_R2 : ℕ := (4 * L_m * R_2) / R_disk
  set R_lo2 : ℕ := max 1 (R_2 - δ_R2)
  set R_hi2 : ℕ := min n (R_2 + δ_R2)
  set R_near : ℕ := min n (R_disk + 4 * L_m)
  -- Collar of `c₁` of width `2 * L_col`
  let hB1 := paperRefinedCellPts_eq_linearBands hn hM c₁
  let col1 := linearStrip n 1 0 (hB1.choose : ℤ) (2 * L_col) ∪
      linearStrip n 1 0 (hB1.choose_spec.choose : ℤ) (2 * L_col) ∪
      linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose : ℤ) (2 * L_col) ∪
      linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose_spec.choose : ℤ) (2 * L_col) ∪
      (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
        let bi := hB1.choose_spec.choose_spec.choose_spec.choose_spec.choose i
        linearStrip n bi.α bi.β bi.lo (2 * L_col) ∪ linearStrip n bi.α bi.β bi.hi (2 * L_col))
  obtain ⟨u₀, v₀B, L₁, L₂, bandsB, _, _, _, hL1Hi, _, hL2Hi, hLPos, hNDivLe, hBIff⟩ :=
    microSubCellPts_eq_fullSquare_linearBands hn hM hm1 hmn B₃
  set L_B : ℕ := max L₁ L₂
  have hLLe : L_B ≤ L_m := max_le hL1Hi hL2Hi
  -- Define complex sum `G(w) = G_1nr(w) + G_II(w)`!
  let FwOf : (Fin n × Fin n) → Finset ((Fin n × Fin n) × (Fin n × Fin n)) := fun w =>
    (C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))
  let isR1NR : (Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun w pv =>
    let e := primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
    rInfVec e ≤ R_2 ∧ ¬ ((D₀ : ℤ) ∣ (aZ.1 * e.1 + aZ.2 * e.2))
  let G : (Fin n × Fin n) → ℂ := fun w =>
    ∑ pv ∈ FwOf w, addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
  let G_1nr : (Fin n × Fin n) → ℂ := fun w =>
    ∑ pv ∈ (FwOf w).filter (isR1NR w),
      addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
  let G_II : (Fin n × Fin n) → ℂ := fun w =>
    ∑ pv ∈ (FwOf w).filter (fun pv => ¬ isR1NR w pv),
      addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
  have hGSplit : ∀ w, G w = G_1nr w + G_II w := fun w => by
    dsimp only [G, G_1nr, G_II]
    exact (Finset.sum_filter_add_sum_filter_not (FwOf w) (isR1NR w) _).symm
  -- Pointwise error envelopes on `w ∈ C₂`:
  let err1NR : (Fin n × Fin n) → ℝ := fun w => ‖G_1nr w‖
  let errNear : (Fin n × Fin n) → ℝ := fun w =>
    (((FwOf w).filter fun pv =>
      rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near).card : ℝ)
  let errRB2 : (Fin n × Fin n) → ℝ := fun w =>
    (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      R_lo1 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi1).card : ℝ)
  let errR2 : (Fin n × Fin n) → ℝ := fun w =>
    (((C₁ ×ˢ B).filter fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      R_lo2 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
      rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi2).card : ℝ)
  let errCol : (Fin n × Fin n) → ℝ := fun w =>
    (((FwOf w).filter fun pv => pv.1 ∈ col1).card : ℝ)
  let errTot : (Fin n × Fin n) → ℝ := fun w =>
    err1NR w + errNear w + errRB2 w + errR2 w + errCol w
  set M_mob : ℝ := 2 * (K_rat : ℝ) * (
    2 * ((2 + 10 * (Fintype.card (PaperBand1DirIdx R0) + 2) : ℕ) : ℝ) *
      ((D₀ : ℝ) * ((n / RB2 : ℕ) : ℝ) * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
       ((D₀ : ℝ) ^ 2) * (((n / RB2 : ℕ) : ℝ) ^ 2) * (D_cut : ℝ)) +
    8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) +
    32 * (m : ℝ) * ((n / RB2 : ℕ) : ℝ) * (L_m : ℝ) +
    64 * ((m : ℝ) ^ 2) * (((n / RB2 : ℕ) : ℝ) ^ 2))
  have hMmobNN : 0 ≤ M_mob := by
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp only [M_mob]; positivity
  by_cases hBEmp : B.Nonempty
  · rcases hBEmp with ⟨v₀, hv₀⟩
    -- Per-micro-cell theorem giving BOTH Cos oscillation AND Sin L¹ norm!
    have hPerCell : ∀ ij : Fin m × Fin m,
        let B₂ : MicroSubCell R0 m := ⟨c₂, ij.1, ij.2⟩
        let S₂ := microSubCellPts hn R0 M_dir hm1 B₂
        (∑ w ∈ S₂, |(G w).re - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, (G y).re) / (S₂.card : ℝ))|) ≤
          (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, errTot w ∧
        (∑ w ∈ S₂, |(G w).im|) ≤ (S₂.card : ℝ) * M_mob + ∑ w ∈ S₂, errTot w := by
      intro ij B₂ S₂
      by_cases hS2 : S₂.Nonempty
      · rcases hS2 with ⟨w₀, hw₀⟩
        set Δ₀ : ℕ := rInfVec ((v₀.1.1 : ℤ) - (w₀.1.1 : ℤ), (v₀.2.1 : ℤ) - (w₀.2.1 : ℤ))
        by_cases hFar0 : R_disk + 2 * L_m < Δ₀
        · -- **FAR-DISK MICRO-CELL**: split `G_II` into `GoodR1Res ∪ GoodR2` (main) + collars (`G_err`)!
          let GoodR1 := (egloPairSet n RB2 R_disk).filter fun kk =>
            kk.2 * RB2 + 2 * L_m < Δ₀ ∧ Δ₀ + 2 * L_m ≤ kk.2 * R_2 ∧
            egloIsInteriorC1 hn R0 M_dir hm1 c₁ B₂ B₃ kk.1 kk.2
          let GoodR2 := (egloPairSet n RB2 R_disk).filter fun kk =>
            kk.2 * R_2 + 2 * L_m < Δ₀ ∧
            egloIsInteriorC1 hn R0 M_dir hm1 c₁ B₂ B₃ kk.1 kk.2
          have hDisj12 : Disjoint GoodR1 GoodR2 := by
            rw [Finset.disjoint_left]; intro kk h1 h2
            have ha := (Finset.mem_filter.mp h1).2.2.1
            have hb := (Finset.mem_filter.mp h2).2.1
            omega
          let GoodAll := GoodR1 ∪ GoodR2
          have hGoodSub : GoodAll ⊆ egloPairSet n RB2 R_disk :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          let G_r1 : (Fin n × Fin n) → ℂ := fun w =>
            ∑ kk ∈ GoodR1,
              ((((gridSubPts B kk.2 ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter fun v =>
                let e := (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (kk.2 : ℤ), ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (kk.2 : ℤ))
                IsPrimitiveVec e ∧ (D₀ : ℤ) ∣ (aZ.1 * e.1 + aZ.2 * e.2)).card : ℝ) : ℂ)
          let G_r2 : (Fin n × Fin n) → ℂ := fun w =>
            ∑ kk ∈ GoodR2,
              ∑ v ∈ (gridSubPts B kk.2 ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter (fun v =>
                IsPrimitiveVec (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (kk.2 : ℤ),
                  ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (kk.2 : ℤ))),
                addChar2D D₀ aZ ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
          let G_main : (Fin n × Fin n) → ℂ := fun w => G_r1 w + G_r2 w
          let G_err : (Fin n × Fin n) → ℂ := fun w => G w - G_main w
          -- Step A: `(G_main).re` has oscillation `≤ M_mob`, AND `|(G_main w).im| ≤ M_mob`!
          have hMainBounds :
              (∀ w ∈ S₂, ∀ w' ∈ S₂, |(G_main w).re - (G_main w').re| ≤ M_mob) ∧
              (∀ w ∈ S₂, |(G_main w).im| ≤ M_mob) := by
            have hNotB : ∀ u ∈ S₂, u ∉ B := fun u hu huB => by
              have hDiff := rInfVec_diff_micro_le hn hm1 hu hw₀ huB hv₀
              have h0 : rInfVec ((u.1.1 : ℤ) - (u.1.1 : ℤ), (u.2.1 : ℤ) - (u.2.1 : ℤ)) = 0 := by simp [rInfVec]
              rw [h0] at hDiff
              have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
            let B_per : ℕ → ℝ := fun k₃ =>
              2 * ((2 + 10 * (Fintype.card (PaperBand1DirIdx R0) + 2) : ℕ) : ℝ) *
                ((D₀ : ℝ) * ((L_B : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) +
              8 * (((L_B : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
              16 * ((n / L_B + 1 : ℕ) : ℝ) * ((L_B : ℝ) / (k₃ : ℝ)) +
              16 * (((n / L_B + 1 : ℕ) : ℝ) ^ 2)
            have hSumBLe : (∑ kk ∈ GoodAll, B_per kk.2) ≤ M_mob := by
              have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              calc ∑ kk ∈ GoodAll, B_per kk.2
                  ≤ ∑ kk ∈ egloPairSet n RB2 R_disk, B_per kk.2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hGoodSub fun _ _ _ => by dsimp only [B_per]; positivity
                _ ≤ M_mob := eglo_mobius_pairSet_sum_le (H := Fintype.card (PaperBand1DirIdx R0) + 2)
                    (D₀ := D₀) (D_cut := D_cut) hn2 hRB2 L_B hLLe hNDivLe
            constructor
            · intro w hw w' hw'
              have hwNot := hNotB w hw; have hw'Not := hNotB w' hw'
              have hReEq : (G_main w).re - (G_main w').re =
                  ((G_r1 w).re - (G_r1 w').re) + ((G_r2 w).re - (G_r2 w').re) := by
                dsimp only [G_main]; rw [Complex.add_re, Complex.add_re]; ring
              rw [hReEq]
              have h1 : |(G_r1 w).re - (G_r1 w').re| ≤ ∑ kk ∈ GoodR1, B_per kk.2 := by
                dsimp only [G_r1]
                simp only [Complex.re_sum, Complex.ofReal_re]
                rw [← Finset.sum_sub_distrib]
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun kk hkk => ?_)
                have hkPair := (Finset.mem_filter.mp hkk).1
                have hk3Pos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                have hMob := mobius_periodic_box_diff_le hn2 hk3Pos hD₀ hDc1 hDcn
                  bandsB B hBIff hLPos aZ true w w' hwNot hw'Not
                dsimp only at hMob
                have hFEq : ∀ u : Fin n × Fin n,
                    ((gridSubPts B kk.2 ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
                      IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ)) ∧
                      (true = true → (D₀ : ℤ) ∣ (aZ.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ)) +
                        aZ.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ))))) =
                    (gridSubPts B kk.2 ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
                      IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ)) ∧
                      (D₀ : ℤ) ∣ (aZ.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (kk.2 : ℤ)) +
                        aZ.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (kk.2 : ℤ))) := fun u => by ext v; simp
                rw [hFEq w, hFEq w'] at hMob
                have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                have hTNN : 0 ≤ ((2 + 10 * (Fintype.card (PaperBand1DirIdx R0) + 2) : ℕ) : ℝ) *
                    ((D₀ : ℝ) * ((L_B : ℝ) / (kk.2 : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
                  positivity
                change _ ≤ _ at hMob
                dsimp only [B_per]; linarith
              have h2 : |(G_r2 w).re - (G_r2 w').re| ≤ ∑ kk ∈ GoodR2, B_per kk.2 := by
                dsimp only [G_r2]
                simp only [Complex.re_sum]
                rw [← Finset.sum_sub_distrib]
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun kk hkk => ?_)
                have hkPair := (Finset.mem_filter.mp hkk).1
                have hk3Pos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                have hMob := (mobius_char_box_bound_le hn2 hk3Pos hD₀ hDc1 hDcn
                  bandsB B hBIff hLPos aZ w w' hwNot hw'Not).1
                simpa only [Complex.re_sum] using hMob
              have hU := Finset.sum_union hDisj12 (f := fun kk => B_per kk.2)
              calc |_ + _| ≤ |(G_r1 w).re - (G_r1 w').re| + |(G_r2 w).re - (G_r2 w').re| := abs_add_le _ _
                _ ≤ (∑ kk ∈ GoodR1, B_per kk.2) + (∑ kk ∈ GoodR2, B_per kk.2) := add_le_add h1 h2
                _ = ∑ kk ∈ GoodAll, B_per kk.2 := hU.symm
                _ ≤ M_mob := hSumBLe
            · intro w hw
              have hwNot := hNotB w hw
              have hIm1 : (G_r1 w).im = 0 := by
                dsimp only [G_r1]; simp [Complex.im_sum]
              have hImEq : (G_main w).im = (G_r2 w).im := by
                dsimp only [G_main]; rw [Complex.add_im, hIm1, zero_add]
              rw [hImEq]
              dsimp only [G_r2]
              rw [Complex.im_sum]
              have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              calc |∑ kk ∈ GoodR2, _|
                  ≤ ∑ kk ∈ GoodR2, |_| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ kk ∈ GoodR2, B_per kk.2 := by
                    refine Finset.sum_le_sum fun kk hkk => ?_
                    have hkPair := (Finset.mem_filter.mp hkk).1
                    have hk3Pos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                    exact (mobius_char_box_bound_le hn2 hk3Pos hD₀ hDc1 hDcn
                      bandsB B hBIff hLPos aZ w w hwNot hwNot).2
                _ ≤ ∑ kk ∈ GoodAll, B_per kk.2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right) fun _ _ _ => by dsimp only [B_per]; positivity
                _ ≤ M_mob := hSumBLe
          -- Step B: For every `w ∈ S₂`, `‖G_err w‖ ≤ errTot w`!
          have hErrNorm : ∀ w ∈ S₂, ‖G_err w‖ ≤ errTot w := fun w hw => by
            let FII := (FwOf w).filter (fun pv => ¬ isR1NR w pv)
            let paramOf : (Fin n × Fin n) × (Fin n × Fin n) → ℤ × ℕ := fun pv =>
              let dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
              let e := primVec dv
              (Int.gcdA e.1 e.2 * ((pv.1.1.1 : ℤ) - (w.1.1 : ℤ)) +
               Int.gcdB e.1 e.2 * ((pv.1.2.1 : ℤ) - (w.2.1 : ℤ)), gcdVec dv)
            have hMapP : ∀ pv ∈ FII, paramOf pv ∈ egloPairSet n RB2 R_disk := fun pv hpv => by
              have hFw := (Finset.mem_filter.mp hpv).1
              rcases Finset.mem_filter.mp hFw with ⟨hProd, h1, h2, h3, hCol, hB3⟩
              have hvB := (Finset.mem_product.mp hProd).2
              have hFarV : R_disk < rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) := by
                have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
              exact (eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV).1
            -- Show `G_main w = ∑ pv ∈ FII.filter (fun pv => paramOf pv ∈ GoodAll), addChar2D ...`!
            have hMainEq : G_main w =
                ∑ pv ∈ FII.filter (fun pv => paramOf pv ∈ GoodAll),
                  addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) := by
              have hFib : (∑ pv ∈ FII.filter (fun pv => paramOf pv ∈ GoodAll),
                    addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) =
                  (∑ kk ∈ GoodR1, ∑ pv ∈ FII.filter (fun pv => paramOf pv = kk),
                    addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) +
                  (∑ kk ∈ GoodR2, ∑ pv ∈ FII.filter (fun pv => paramOf pv = kk),
                    addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := paramOf) (t := GoodAll)
                  (fun pv hpv => (Finset.mem_filter.mp hpv).2)]
                rw [Finset.sum_union hDisj12]
                congr 1 <;> refine Finset.sum_congr rfl fun kk hkk => Finset.sum_congr ?_ (fun _ _ => rfl)
                · ext pv; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ Finset.mem_union_left _ hkk⟩, e⟩⟩
                · ext pv; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ Finset.mem_union_right _ hkk⟩, e⟩⟩
              rw [hFib]; dsimp only [G_main]; congr 1
              · -- GoodR1: every term has `RB2 < q ≤ R_2`, so `¬ isR1NR` ↔ `D₀ ∣ a · e`, and `addChar2D = 1`!
                refine Finset.sum_congr rfl fun kk hkk => ?_
                rcases Finset.mem_filter.mp hkk with ⟨hkPair, hkLow, hkHiR2, hkInt⟩
                have hEqSet : FII.filter (fun pv => paramOf pv = kk) =
                    (C₁ ×ˢ B).filter (fun pv =>
                      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                      gcdVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.2 ∧
                      (pv.1.1.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).1 ∧
                      (pv.1.2.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).2 ∧
                      (D₀ : ℤ) ∣ (aZ.1 * (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))).1 +
                        aZ.2 * (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))).2)) := by
                  ext pv; simp only [FII, FwOf, isR1NR, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨⟨hProd, h1, h2, h3, hCol, hB3⟩, hNotNR⟩, hEqP⟩
                    have hvB := (Finset.mem_product.mp hProd).2
                    set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
                    have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                    have hFarV : R_disk < rInfVec dv := by
                      have := (abs_le.mp hDiff).1; dsimp only [dv, Δ₀, L_m] at hFar0 hDiff this ⊢; omega
                    have hEx := eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV
                    have hEq1 : (paramOf pv).1 = kk.1 := congrArg Prod.fst hEqP
                    have hEq2 : (paramOf pv).2 = kk.2 := congrArg Prod.snd hEqP
                    have hRdv : rInfVec dv = kk.2 * rInfVec (primVec dv) := by
                      conv_lhs => rw [← mul_primVec_eq dv]
                      change gcdVec dv = kk.2 at hEq2; rw [hEq2]
                      unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
                    have hqLeR2 : rInfVec (primVec dv) ≤ R_2 := by
                      have h2' := (abs_le.mp hDiff).2
                      have hkPos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                      have hLe : kk.2 * rInfVec (primVec dv) ≤ kk.2 * R_2 := by
                        rw [← hRdv]; dsimp only [dv, Δ₀, L_m] at hkHiR2 hDiff h2' ⊢; omega
                      exact Nat.le_of_mul_le_mul_left hLe hkPos
                    have hDvd : (D₀ : ℤ) ∣ (aZ.1 * (primVec dv).1 + aZ.2 * (primVec dv).2) := by
                      by_contra hNd; exact hNotNR ⟨hqLeR2, hNd⟩
                    refine ⟨hProd, h1, h2, h3, hCol, hEq2, ?_, ?_, hDvd⟩
                    · rw [← hEq1, ← hEq2]; exact hEx.2.2.2.2.2.1
                    · rw [← hEq1, ← hEq2]; exact hEx.2.2.2.2.2.2.1
                  · rintro ⟨hProd, h1, h2, h3, hCol, hGcd, hpx, hpy, hDvd⟩
                    have hvB := (Finset.mem_product.mp hProd).2
                    set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
                    have hdvNe : dv ≠ (0, 0) := fun h0 => h2 (Prod.ext
                      (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
                      (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
                    have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                    have hRdv : rInfVec dv = kk.2 * rInfVec (primVec dv) := by
                      conv_lhs => rw [← mul_primVec_eq dv]
                      rw [hGcd]; unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
                    have hB3 : RB2 < rInfVec (primVec dv) := by
                      have h1' := (abs_le.mp hDiff).1
                      have hGt : kk.2 * RB2 < kk.2 * rInfVec (primVec dv) := by
                        rw [← hRdv]; dsimp only [dv, Δ₀, L_m] at hkLow hDiff h1' ⊢; omega
                      exact Nat.lt_of_mul_lt_mul_left hGt
                    have hMul := mul_primVec_eq dv; rw [hGcd] at hMul
                    have hkPos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                    have hDivX : dv.1 / (kk.2 : ℤ) = (primVec dv).1 := by
                      have hx : dv.1 = (kk.2 : ℤ) * (primVec dv).1 := (congrArg Prod.fst hMul).symm
                      rw [hx, Int.mul_ediv_cancel_left _ (by omega)]
                    have hDivY : dv.2 / (kk.2 : ℤ) = (primVec dv).2 := by
                      have hy : dv.2 = (kk.2 : ℤ) * (primVec dv).2 := (congrArg Prod.snd hMul).symm
                      rw [hy, Int.mul_ediv_cancel_left _ (by omega)]
                    have hpwX : (pv.1.1.1 : ℤ) - (w.1.1 : ℤ) = kk.1 * (primVec dv).1 := by
                      unfold egloPZ at hpx; dsimp only at hpx; change (pv.1.1.1 : ℤ) = (w.1.1 : ℤ) + kk.1 * (dv.1 / (kk.2 : ℤ)) at hpx
                      rw [hDivX] at hpx; linarith
                    have hpwY : (pv.1.2.1 : ℤ) - (w.2.1 : ℤ) = kk.1 * (primVec dv).2 := by
                      unfold egloPZ at hpy; dsimp only at hpy; change (pv.1.2.1 : ℤ) = (w.2.1 : ℤ) + kk.1 * (dv.2 / (kk.2 : ℤ)) at hpy
                      rw [hDivY] at hpy; linarith
                    have hPrimE : IsPrimitiveVec (primVec dv) := isPrimitiveVec_primVec hdvNe
                    have hb := Int.gcd_eq_gcd_ab (primVec dv).1 (primVec dv).2
                    change Int.gcd (primVec dv).1 (primVec dv).2 = 1 at hPrimE; rw [hPrimE] at hb; norm_num at hb
                    have hk1Eq : (paramOf pv).1 = kk.1 := by
                      change (primVec dv).1.gcdA (primVec dv).2 * ((pv.1.1.1 : ℤ) - (w.1.1 : ℤ)) +
                        (primVec dv).1.gcdB (primVec dv).2 * ((pv.1.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.1
                      rw [hpwX, hpwY]; linear_combination -kk.1 * hb
                    exact ⟨⟨⟨hProd, h1, h2, h3, hCol, hB3⟩, fun hNR => hNR.2 hDvd⟩, Prod.ext hk1Eq hGcd⟩
                rw [hEqSet]
                have hVal1 : ∀ pv ∈ (C₁ ×ˢ B).filter (fun pv =>
                    pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                    gcdVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.2 ∧
                    (pv.1.1.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).1 ∧
                    (pv.1.2.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).2 ∧
                    (D₀ : ℤ) ∣ (aZ.1 * (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))).1 +
                      aZ.2 * (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))).2)),
                    addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = 1 := fun pv hpv => by
                  rcases Finset.mem_filter.mp hpv with ⟨_, _, _, _, _, hGcd, _, _, hDvd⟩
                  set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
                  have hMul := mul_primVec_eq dv; rw [hGcd] at hMul
                  change addChar2D D₀ aZ dv = 1
                  rw [← hMul]
                  exact addChar2D_eq_one_of_dvd_dot hD₀ aZ (primVec dv) (kk.2 : ℤ) hDvd
                rw [Finset.sum_congr rfl hVal1]
                have hBij := eglo_interior_fiber_sum_eq (RB2 := RB2) (R_disk := R_disk)
                  hn hm1 hRD1 c₁ B₂ B₃ hw₀ hv₀ hFar0 hkPair hkInt
                  (fun e => (D₀ : ℤ) ∣ (aZ.1 * e.1 + aZ.2 * e.2)) (fun _ => (1 : ℂ)) hw
                trans ∑ v ∈ (gridSubPts B kk.2 ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter (fun v =>
                    let e := (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (kk.2 : ℤ), ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (kk.2 : ℤ))
                    IsPrimitiveVec e ∧ (D₀ : ℤ) ∣ (aZ.1 * e.1 + aZ.2 * e.2)), (1 : ℂ)
                · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
                · refine (Eq.trans ?_ hBij.symm).trans ?_ <;>
                    (refine Finset.sum_congr ?_ fun _ _ => rfl; ext x; simp only [Finset.mem_filter]; rfl)
              · -- GoodR2: every term has `q > R_2 ≥ RB2`, so `¬ isR1NR` holds AUTOMATICALLY!
                refine Finset.sum_congr rfl fun kk hkk => ?_
                rcases Finset.mem_filter.mp hkk with ⟨hkPair, hkR2, hkInt⟩
                have hEqSet : FII.filter (fun pv => paramOf pv = kk) =
                    (C₁ ×ˢ B).filter (fun pv =>
                      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                      gcdVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.2 ∧
                      (pv.1.1.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).1 ∧
                      (pv.1.2.1 : ℤ) = (egloPZ kk.1 kk.2 w pv.2).2) := by
                  ext pv; simp only [FII, FwOf, isR1NR, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨⟨hProd, h1, h2, h3, hCol, hB3⟩, _⟩, hEqP⟩
                    have hvB := (Finset.mem_product.mp hProd).2
                    have hFarV : R_disk < rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) := by
                      have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                      have := (abs_le.mp hDiff).1; dsimp only [Δ₀, L_m] at hFar0 hDiff this; omega
                    have hEx := eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV
                    have hEq1 : (paramOf pv).1 = kk.1 := congrArg Prod.fst hEqP
                    have hEq2 : (paramOf pv).2 = kk.2 := congrArg Prod.snd hEqP
                    refine ⟨hProd, h1, h2, h3, hCol, hEq2, ?_, ?_⟩
                    · rw [← hEq1, ← hEq2]; exact hEx.2.2.2.2.2.1
                    · rw [← hEq1, ← hEq2]; exact hEx.2.2.2.2.2.2.1
                  · rintro ⟨hProd, h1, h2, h3, hCol, hGcd, hpx, hpy⟩
                    have hvB := (Finset.mem_product.mp hProd).2
                    set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
                    have hdvNe : dv ≠ (0, 0) := fun h0 => h2 (Prod.ext
                      (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
                      (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
                    have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                    have hRdv : rInfVec dv = kk.2 * rInfVec (primVec dv) := by
                      conv_lhs => rw [← mul_primVec_eq dv]
                      rw [hGcd]; unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
                    have hGtR2 : R_2 < rInfVec (primVec dv) := by
                      have h1' := (abs_le.mp hDiff).1
                      have hGt : kk.2 * R_2 < kk.2 * rInfVec (primVec dv) := by
                        rw [← hRdv]; dsimp only [dv, Δ₀, L_m] at hkR2 hDiff h1' ⊢; omega
                      exact Nat.lt_of_mul_lt_mul_left hGt
                    have hB3 : RB2 < rInfVec (primVec dv) := lt_of_le_of_lt hRB2R2 hGtR2
                    have hMul := mul_primVec_eq dv; rw [hGcd] at hMul
                    have hkPos : 0 < kk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkPair).1).2).1
                    have hDivX : dv.1 / (kk.2 : ℤ) = (primVec dv).1 := by
                      have hx : dv.1 = (kk.2 : ℤ) * (primVec dv).1 := (congrArg Prod.fst hMul).symm
                      rw [hx, Int.mul_ediv_cancel_left _ (by omega)]
                    have hDivY : dv.2 / (kk.2 : ℤ) = (primVec dv).2 := by
                      have hy : dv.2 = (kk.2 : ℤ) * (primVec dv).2 := (congrArg Prod.snd hMul).symm
                      rw [hy, Int.mul_ediv_cancel_left _ (by omega)]
                    have hpwX : (pv.1.1.1 : ℤ) - (w.1.1 : ℤ) = kk.1 * (primVec dv).1 := by
                      unfold egloPZ at hpx; dsimp only at hpx; change (pv.1.1.1 : ℤ) = (w.1.1 : ℤ) + kk.1 * (dv.1 / (kk.2 : ℤ)) at hpx
                      rw [hDivX] at hpx; linarith
                    have hpwY : (pv.1.2.1 : ℤ) - (w.2.1 : ℤ) = kk.1 * (primVec dv).2 := by
                      unfold egloPZ at hpy; dsimp only at hpy; change (pv.1.2.1 : ℤ) = (w.2.1 : ℤ) + kk.1 * (dv.2 / (kk.2 : ℤ)) at hpy
                      rw [hDivY] at hpy; linarith
                    have hPrimE : IsPrimitiveVec (primVec dv) := isPrimitiveVec_primVec hdvNe
                    have hb := Int.gcd_eq_gcd_ab (primVec dv).1 (primVec dv).2
                    change Int.gcd (primVec dv).1 (primVec dv).2 = 1 at hPrimE; rw [hPrimE] at hb; norm_num at hb
                    have hk1Eq : (paramOf pv).1 = kk.1 := by
                      change (primVec dv).1.gcdA (primVec dv).2 * ((pv.1.1.1 : ℤ) - (w.1.1 : ℤ)) +
                        (primVec dv).1.gcdB (primVec dv).2 * ((pv.1.2.1 : ℤ) - (w.2.1 : ℤ)) = kk.1
                      rw [hpwX, hpwY]; linear_combination -kk.1 * hb
                    exact ⟨⟨⟨hProd, h1, h2, h3, hCol, hB3⟩, fun hNR => by omega⟩, Prod.ext hk1Eq hGcd⟩
                rw [hEqSet]
                have hBij := eglo_interior_fiber_sum_eq (RB2 := RB2) (R_disk := R_disk)
                  hn hm1 hRD1 c₁ B₂ B₃ hw₀ hv₀ hFar0 hkPair hkInt (fun _ => True)
                  (fun v => addChar2D D₀ aZ ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) hw
                simp only [and_true] at hBij
                exact hBij.symm
            -- Hence `G_err w = G_1nr w + ∑ pv ∈ FII.filter (paramOf ∉ GoodAll), addChar2D ...`!
            have hErrEq : G_err w = G_1nr w +
                ∑ pv ∈ FII.filter (fun pv => paramOf pv ∉ GoodAll),
                  addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) := by
              dsimp only [G_err]
              rw [hGSplit w, hMainEq]
              have hP := Finset.sum_filter_add_sum_filter_not FII (fun pv => paramOf pv ∈ GoodAll)
                (fun pv => addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))
              dsimp only [G_II]; rw [← hP]; ring
            have hNormChar : ∀ pv : (Fin n × Fin n) × (Fin n × Fin n),
                ‖addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ = 1 := fun _ => by
              unfold addChar2D; exact Complex.norm_exp_ofReal_mul_I _
            have hTailNorm : ‖∑ pv ∈ FII.filter (fun pv => paramOf pv ∉ GoodAll),
                  addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ ≤
                ((FII.filter (fun pv => paramOf pv ∉ GoodAll)).card : ℝ) := by
              calc ‖∑ pv ∈ _, _‖
                  ≤ ∑ pv ∈ _, ‖addChar2D _ _ _‖ := norm_sum_le _ _
                _ = ((FII.filter (fun pv => paramOf pv ∉ GoodAll)).card : ℝ) := by
                    simp_rw [hNormChar]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            -- Every `pv ∈ FII` with `paramOf pv ∉ GoodAll` lies in `errRB2 ∪ errR2 ∪ errCol`!
            have hCardSub : (FII.filter (fun pv => paramOf pv ∉ GoodAll)).card ≤
                ((C₁ ×ˢ B).filter fun pv =>
                  pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                  R_lo1 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                  rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi1).card +
                ((C₁ ×ˢ B).filter fun pv =>
                  pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                  R_lo2 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                  rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi2).card +
                ((FwOf w).filter fun pv => pv.1 ∈ col1).card := by
              let S_rb := (C₁ ×ˢ B).filter fun pv =>
                pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                R_lo1 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi1
              let S_r2 := (C₁ ×ˢ B).filter fun pv =>
                pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
                R_lo2 ≤ rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
                rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ R_hi2
              let S_c1 := (FwOf w).filter fun pv => pv.1 ∈ col1
              have hSub : FII.filter (fun pv => paramOf pv ∉ GoodAll) ⊆ (S_rb ∪ S_r2) ∪ S_c1 := by
                intro pv hpv
                rcases Finset.mem_filter.mp hpv with ⟨hFII, hNotG⟩
                have hkk := hMapP pv hFII
                have hFw := (Finset.mem_filter.mp hFII).1
                rcases Finset.mem_filter.mp hFw with ⟨hProd, h1, h2, h3, hCol, hB3⟩
                rcases Finset.mem_product.mp hProd with ⟨hpC1, hvB⟩
                set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
                have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                have hFarV : R_disk < rInfVec dv := by
                  have := (abs_le.mp hDiff).1; dsimp only [dv, Δ₀, L_m] at hFar0 hDiff this ⊢; omega
                have hEx := eglo_triple_params_mem_pairSet hRB2 hRD1 h1 h2 h3 hCol hB3 hFarV
                have hRdv : rInfVec dv = (paramOf pv).2 * rInfVec (primVec dv) := by
                  conv_lhs => rw [← mul_primVec_eq dv]
                  unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]; rfl
                dsimp only [dv] at hRdv; rw [hRdv] at hDiff
                have hqn : rInfVec (primVec dv) ≤ n := by
                  have hRLe : rInfVec dv ≤ n := by unfold rInfVec; dsimp only [dv]; omega
                  nlinarith [hEx.2.1]
                by_cases hInt : egloIsInteriorC1 hn R0 M_dir hm1 c₁ B₂ B₃ (paramOf pv).1 (paramOf pv).2
                · by_cases hLowRB : (paramOf pv).2 * RB2 + 2 * L_m < Δ₀
                  · -- Either `R_2`-collar! (Cannot be `≥ Δ₀ + 2 L_m` since then in `GoodR1`, nor `< Δ₀ - 2 L_m` since then in `GoodR2`!)
                    have hNotHi : ¬ (Δ₀ + 2 * L_m ≤ (paramOf pv).2 * R_2) := fun h =>
                      hNotG (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkk, hLowRB, h, hInt⟩))
                    have hNotLo : ¬ ((paramOf pv).2 * R_2 + 2 * L_m < Δ₀) := fun h =>
                      hNotG (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkk, h, hInt⟩))
                    have hAnn := q_mem_annulus_of_k3_collar (R_disk := R_disk) (L_m := L_m) (R_cut := R_2)
                      hRD1 (by omega : 1 ≤ rInfVec (primVec dv)) hqn hFar0 ⟨by omega, by omega⟩ hDiff
                    exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hProd, h1, h2, h3, hCol, hAnn.1, hAnn.2⟩))
                  · -- `RB2`-collar!
                    have hKHi : (paramOf pv).2 * RB2 < Δ₀ + 2 * L_m := by
                      have h2' := (abs_le.mp hDiff).2
                      have hLt : (paramOf pv).2 * RB2 < (paramOf pv).2 * rInfVec (primVec dv) :=
                        Nat.mul_lt_mul_of_pos_left hB3 hEx.2.1
                      dsimp only [dv] at hLt
                      dsimp only [Δ₀, L_m] at hDiff h2' ⊢; omega
                    have hAnn := q_mem_annulus_of_k3_collar (R_disk := R_disk) (L_m := L_m) (R_cut := RB2)
                      hRD1 (by omega : 1 ≤ rInfVec (primVec dv)) hqn hFar0 ⟨by omega, hKHi⟩ hDiff
                    exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hProd, h1, h2, h3, hCol, hAnn.1, hAnn.2⟩))
                · -- Non-interior `→ pv.1 ∈ col1`!
                  have hMemCol := eglo_noninterior_mem_collar hn hM hm1 c₁ B₂ B₃ hkk hInt
                    hw hpC1 hvB hEx.2.2.1 hEx.2.2.2.1 hEx.2.2.2.2.2.1 hEx.2.2.2.2.2.2.1
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hFw, hMemCol⟩)
              have h1 := Finset.card_le_card hSub
              have h2 := Finset.card_union_le (S_rb ∪ S_r2) S_c1
              have h3 := Finset.card_union_le S_rb S_r2
              exact le_trans h1 (le_trans h2 (Nat.add_le_add_right h3 _))
            have hCardR : ((FII.filter (fun pv => paramOf pv ∉ GoodAll)).card : ℝ) ≤
                errRB2 w + errR2 w + errCol w := by dsimp only [errRB2, errR2, errCol]; exact_mod_cast hCardSub
            rw [hErrEq]
            have hTri := norm_add_le (G_1nr w) (∑ pv ∈ FII.filter (fun pv => paramOf pv ∉ GoodAll),
              addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))
            have hNearNN : 0 ≤ errNear w := Nat.cast_nonneg _
            dsimp only [errTot, err1NR]
            linarith
          -- Step C: Combine `G = G_main + G_err` for BOTH `.re` (oscillation) and `.im` (L¹ norm)!
          have hS2Pos : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w₀, hw₀⟩)
          constructor
          · have hSplit : ∀ w ∈ S₂,
                |(G w).re - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, (G y).re) / (S₂.card : ℝ))| ≤
                |(G_main w).re - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, (G_main y).re) / (S₂.card : ℝ))| +
                |(G_err w).re - (if (S₂.card : ℝ) = 0 then 0 else (∑ y ∈ S₂, (G_err y).re) / (S₂.card : ℝ))| := fun w _ => by
              simp only [hS2Pos.ne', ↓reduceIte]
              have hEq : (G w).re - (∑ y ∈ S₂, (G y).re) / (S₂.card : ℝ) =
                  ((G_main w).re - (∑ y ∈ S₂, (G_main y).re) / (S₂.card : ℝ)) +
                  ((G_err w).re - (∑ y ∈ S₂, (G_err y).re) / (S₂.card : ℝ)) := by
                have hSum : ∑ y ∈ S₂, (G y).re = (∑ y ∈ S₂, (G_main y).re) + (∑ y ∈ S₂, (G_err y).re) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun y _ => by dsimp only [G_err]; rw [Complex.sub_re]; ring
                rw [hSum, add_div]; dsimp only [G_err]; rw [Complex.sub_re]; ring
              rw [hEq]; exact abs_add_le _ _
            calc ∑ w ∈ S₂, |(G w).re - _|
                ≤ (∑ w ∈ S₂, |(G_main w).re - _|) + (∑ w ∈ S₂, |(G_err w).re - _|) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hSplit
              _ ≤ (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, |(G_err w).re| :=
                  add_le_add (sum_abs_sub_avg_le_card_mul_osc S₂ (fun y => (G_main y).re) hMmobNN hMainBounds.1)
                    (sum_abs_sub_avg_le_two_sum_abs S₂ (fun y => (G_err y).re))
              _ ≤ (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, errTot w := by
                  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => ?_) (by norm_num : (0 : ℝ) ≤ 2))
                  exact le_trans (Complex.abs_re_le_norm _) (hErrNorm w hw)
          · calc ∑ w ∈ S₂, |(G w).im|
                ≤ ∑ w ∈ S₂, (|(G_main w).im| + |(G_err w).im|) := Finset.sum_le_sum fun w _ => by
                  have hEq : (G w).im = (G_main w).im + (G_err w).im := by dsimp only [G_err]; rw [Complex.sub_im]; ring
                  rw [hEq]; exact abs_add_le _ _
              _ = (∑ w ∈ S₂, |(G_main w).im|) + (∑ w ∈ S₂, |(G_err w).im|) := Finset.sum_add_distrib
              _ ≤ (S₂.card : ℝ) * M_mob + ∑ w ∈ S₂, errTot w := by
                  refine add_le_add ?_ (Finset.sum_le_sum fun w hw => le_trans (Complex.abs_im_le_norm _) (hErrNorm w hw))
                  calc ∑ w ∈ S₂, |(G_main w).im|
                      ≤ ∑ _w ∈ S₂, M_mob := Finset.sum_le_sum hMainBounds.2
                    _ = (S₂.card : ℝ) * M_mob := by rw [Finset.sum_const, nsmul_eq_mul]
        · -- **NEAR-DISK MICRO-CELL**: `‖G w‖ ≤ ‖G_1nr w‖ + errNear w ≤ errTot w`!
          have hNearNorm : ∀ w ∈ S₂, ‖G w‖ ≤ errTot w := fun w hw => by
            have hNormChar : ∀ pv : (Fin n × Fin n) × (Fin n × Fin n),
                ‖addChar2D D₀ aZ ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ = 1 := fun _ => by
              unfold addChar2D; exact Complex.norm_exp_ofReal_mul_I _
            have hG2 : ‖G_II w‖ ≤ errNear w := by
              have hSub : (FwOf w).filter (fun pv => ¬ isR1NR w pv) ⊆
                  (FwOf w).filter (fun pv =>
                    rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near) := by
                intro pv hpv
                have hFw := (Finset.mem_filter.mp hpv).1
                have hvB := (Finset.mem_product.mp (Finset.mem_filter.mp hFw).1).2
                have hDiff := rInfVec_diff_micro_le hn hm1 hw hw₀ hvB hv₀
                have h2' := (abs_le.mp hDiff).2
                have hRLeN : rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ n := by
                  unfold rInfVec; omega
                exact Finset.mem_filter.mpr ⟨hFw, le_min hRLeN (by dsimp only [Δ₀, L_m] at hFar0 hDiff h2'; omega)⟩
              calc ‖G_II w‖
                  ≤ ∑ pv ∈ (FwOf w).filter (fun pv => ¬ isR1NR w pv), ‖addChar2D _ _ _‖ := norm_sum_le _ _
                _ = (((FwOf w).filter (fun pv => ¬ isR1NR w pv)).card : ℝ) := by
                    simp_rw [hNormChar]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ errNear w := by dsimp only [errNear]; exact_mod_cast Finset.card_le_card hSub
            rw [hGSplit w]
            have hTri := norm_add_le (G_1nr w) (G_II w)
            have hNN1 : 0 ≤ errRB2 w := Nat.cast_nonneg _
            have hNN2 : 0 ≤ errR2 w := Nat.cast_nonneg _
            have hNN3 : 0 ≤ errCol w := Nat.cast_nonneg _
            dsimp only [errTot, err1NR]; linarith
          constructor
          · calc ∑ w ∈ S₂, |(G w).re - _|
                ≤ 2 * ∑ w ∈ S₂, |(G w).re| := sum_abs_sub_avg_le_two_sum_abs S₂ (fun y => (G y).re)
              _ ≤ 2 * ∑ w ∈ S₂, errTot w :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => le_trans (Complex.abs_re_le_norm _) (hNearNorm w hw)) (by norm_num)
              _ ≤ (S₂.card : ℝ) * M_mob + 2 * ∑ w ∈ S₂, errTot w := by
                  have : 0 ≤ (S₂.card : ℝ) * M_mob := mul_nonneg (Nat.cast_nonneg _) hMmobNN; linarith
          · calc ∑ w ∈ S₂, |(G w).im|
                ≤ ∑ w ∈ S₂, errTot w := Finset.sum_le_sum fun w hw => le_trans (Complex.abs_im_le_norm _) (hNearNorm w hw)
              _ ≤ (S₂.card : ℝ) * M_mob + ∑ w ∈ S₂, errTot w := by
                  have : 0 ≤ (S₂.card : ℝ) * M_mob := mul_nonneg (Nat.cast_nonneg _) hMmobNN; linarith
      · have hEmp : S₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS2
        rw [hEmp]; simp
    -- Global error sums over `C₂`!
    have hSumCard : (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
        ((n : ℝ) ^ 2) := by
      have h1 : (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) = (C₂.card : ℝ) := by
        have hEq := sum_microSubCellPts_eq_cell hn R0 M_dir hm1 c₂ (fun _ => (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hEq; exact hEq
      rw [h1]
      have hLe : C₂.card ≤ n * n := by
        calc C₂.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast (by simpa [sq] using hLe : C₂.card ≤ n ^ 2)
    have hSum1NR : (∑ w ∈ C₂, err1NR w) ≤ egloRange1NonResErr n m D₀ R_2 B3c := by
      have hEq : ∀ w ∈ C₂, (FwOf w).filter (isR1NR w) =
          (C₁ ×ˢ B).filter (fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            let e := primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
            RB2 < rInfVec e ∧ rInfVec e ≤ R_2 ∧ ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * e.1 + (a.1.2 : ℤ) * e.2))) := fun w _ => by
        ext pv; simp only [FwOf, isR1NR, aZ, Finset.mem_filter]; tauto
      have hCongr : (∑ w ∈ C₂, err1NR w) =
          ∑ w ∈ C₂, ‖∑ pv ∈ (C₁ ×ˢ B).filter (fun pv =>
              pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
              let e := primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
              RB2 < rInfVec e ∧ rInfVec e ≤ R_2 ∧ ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * e.1 + (a.1.2 : ℤ) * e.2))),
            addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
              ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ :=
        Finset.sum_congr rfl fun w hw => by dsimp only [err1NR, G_1nr]; rw [hEq w hw]
      rw [hCongr]
      exact band3_range1_nonres_sum_le hn2 hM hRB2 hm1 hD₀ hR2n a c₁ c₂ B₃
    have hSumNear : (∑ w ∈ C₂, errNear w) ≤ egloNearDiskErr n m R_disk B3c := by
      have hCongr : ∀ w ∈ C₂, errNear w =
          (((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
            rInfVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ≤ R_near).card : ℝ) := fun w _ => by
        dsimp only [errNear, FwOf]; congr 1; congr 1; ext pv; simp only [Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hCongr]
      exact sum_errNear_C2_le hn2 hRB2 C₁ C₂ B
    have hSumRB2 : (∑ w ∈ C₂, errRB2 w) ≤ egloAnnulusErr n m R_disk RB2 B3c :=
      sum_errAnnulus_C2_le (m := m) (R_disk := R_disk) (R_cut := RB2) C₁ C₂ B
    have hSumR2 : (∑ w ∈ C₂, errR2 w) ≤ egloAnnulusErr n m R_disk R_2 B3c :=
      sum_errAnnulus_C2_le (m := m) (R_disk := R_disk) (R_cut := R_2) C₁ C₂ B
    have hSumCol : (∑ w ∈ C₂, errCol w) ≤ egloCollarStripErr n R0 RB2 m R_disk B3c := by
      have hCongr : ∀ w ∈ C₂, errCol w =
          (((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            RB2 < rInfVec (primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) ∧
            pv.1 ∈ col1).card : ℝ) := fun w _ => by
        dsimp only [errCol, FwOf]; congr 1; congr 1; ext pv; simp only [Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hCongr]
      exact sum_errCol_C2_le hn2 hM hRB2 c₁ C₁ C₂ B
    have hSumErrTot : (∑ w ∈ C₂, errTot w) ≤ E_err := by
      have hEq : ∑ w ∈ C₂, errTot w =
          (∑ w ∈ C₂, err1NR w) + (∑ w ∈ C₂, errNear w) + (∑ w ∈ C₂, errRB2 w) +
          (∑ w ∈ C₂, errR2 w) + (∑ w ∈ C₂, errCol w) := by
        dsimp only [errTot]; simp only [Finset.sum_add_distrib]
      rw [hEq]; dsimp only [E_err]; linarith
    have hMobEq : ((n : ℝ) ^ 2) * M_mob = egloMobiusErr n R0 RB2 m R_disk D_cut D₀ := by
      unfold egloMobiusErr; dsimp only [M_mob, L_m, K_rat]
    -- Finish BOTH parts!
    constructor
    · have hRewrite : ∀ ij : Fin m × Fin m, ∀ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
          |(∑ v ∈ B, band3CollinearPairsCos D₀ a RB2 v C₁ {w} false) -
           egloT2Hat hn R0 M_dir RB2 D₀ hm1 a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| =
          |(G w).re - (if ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ) = 0 then 0 else
            (∑ y ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, (G y).re) /
            ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ))| := fun ij w _ => by
        rw [(sum_band3CollinearPairsCos_Sin_eq_complex a RB2 C₁ B w).1]
        congr 1; congr 1
        unfold egloT2Hat
        change (if ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ) = 0 then 0 else
          (∑ v ∈ B, band3CollinearPairsCos D₀ a RB2 v C₁ (microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩) false) /
          ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) = _
        rw [← sum_w_band3CollinearPairsCos_singleton_eq a RB2 C₁ _ B]
        have hEqG : (∑ y ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
              ∑ v ∈ B, band3CollinearPairsCos D₀ a RB2 v C₁ {y} false) =
            ∑ y ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, (G y).re :=
          Finset.sum_congr rfl fun y _ => (sum_band3CollinearPairsCos_Sin_eq_complex a RB2 C₁ B y).1
        rw [hEqG]
      calc ∑ ij : Fin m × Fin m, ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, _
          = ∑ ij : Fin m × Fin m, ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
              |(G w).re - _| := Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hRewrite ij)
        _ ≤ ∑ ij : Fin m × Fin m,
              (((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ) * M_mob +
               2 * ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, errTot w) :=
            Finset.sum_le_sum fun ij _ => (hPerCell ij).1
        _ = (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) * M_mob +
            2 * ∑ w ∈ C₂, errTot w := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                sum_microSubCellPts_eq_cell hn R0 M_dir hm1 c₂]
        _ ≤ ((n : ℝ) ^ 2) * M_mob + 2 * E_err :=
            add_le_add (mul_le_mul_of_nonneg_right hSumCard hMmobNN) (by linarith)
        _ = egloMobiusErr n R0 RB2 m R_disk D_cut D₀ + 2 * E_err := by rw [hMobEq]
    · have hRewrite : (∑ w ∈ C₂, |∑ v ∈ B, band3CollinearPairsSin D₀ a RB2 v C₁ {w} false|) =
          ∑ ij : Fin m × Fin m, ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, |(G w).im| := by
        rw [sum_microSubCellPts_eq_cell hn R0 M_dir hm1 c₂]
        exact Finset.sum_congr rfl fun w _ => by rw [(sum_band3CollinearPairsCos_Sin_eq_complex a RB2 C₁ B w).2]
      rw [hRewrite]
      calc ∑ ij : Fin m × Fin m, ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, |(G w).im|
          ≤ ∑ ij : Fin m × Fin m,
              (((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ) * M_mob +
               ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩, errTot w) :=
            Finset.sum_le_sum fun ij _ => (hPerCell ij).2
        _ = (∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩).card : ℝ)) * M_mob +
            ∑ w ∈ C₂, errTot w := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_microSubCellPts_eq_cell hn R0 M_dir hm1 c₂]
        _ ≤ ((n : ℝ) ^ 2) * M_mob + E_err :=
            add_le_add (mul_le_mul_of_nonneg_right hSumCard hMmobNN) hSumErrTot
        _ = egloMobiusErr n R0 RB2 m R_disk D_cut D₀ + E_err := by rw [hMobEq]
  · -- Empty `B`: both LHS = 0 ≤ RHS!
    have hEmp : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBEmp
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hRHS1 : 0 ≤ egloMobiusErr n R0 RB2 m R_disk D_cut D₀ + 2 * E_err := by
      dsimp only [E_err]
      unfold egloMobiusErr egloRange1NonResErr egloNearDiskErr egloAnnulusErr egloCollarStripErr
      positivity
    have hRHS2 : 0 ≤ egloMobiusErr n R0 RB2 m R_disk D_cut D₀ + E_err := by
      dsimp only [E_err]
      unfold egloMobiusErr egloRange1NonResErr egloNearDiskErr egloAnnulusErr egloCollarStripErr
      positivity
    constructor
    · have h0 : (∑ ij : Fin m × Fin m, ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
          |(∑ v ∈ B, band3CollinearPairsCos D₀ a RB2 v C₁ {w} false) -
           egloT2Hat hn R0 M_dir RB2 D₀ hm1 a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) = 0 :=
        Finset.sum_eq_zero fun ij _ => Finset.sum_eq_zero fun w _ => by
          unfold egloT2Hat; dsimp only
          have hB0 : ∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
              band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩) false = 0 := by
            change ∑ v ∈ B, _ = 0; rw [hEmp, Finset.sum_empty]
          rw [hB0, hEmp]; simp
      rw [h0]; exact hRHS1
    · have h0 : (∑ w ∈ C₂, |∑ v ∈ B, band3CollinearPairsSin D₀ a RB2 v C₁ {w} false|) = 0 :=
        Finset.sum_eq_zero fun w _ => by rw [hEmp]; simp
      rw [h0]; exact hRHS2

/-- **FINITE-`n` COORDINATE-2 CHARACTER `L¹` OSCILLATION (`egloT2Hat_L1_osc_le`)**. -/
theorem egloT2Hat_L1_osc_le {n R0 M_dir RB2 D₀ m R_disk R_2 D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hRB2R2 : RB2 ≤ R_2) (hR2n : R_2 ≤ n)
    (hD₀ : 0 < D₀) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    (∑ ij : Fin m × Fin m,
      ∑ w ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₂, ij.1, ij.2⟩,
        |(∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
            band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
         egloT2Hat hn R0 M_dir RB2 D₀ hm1 a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut D₀ +
      2 * (egloRange1NonResErr n m D₀ R_2 B3c +
           egloNearDiskErr n m R_disk B3c +
           egloAnnulusErr n m R_disk RB2 B3c +
           egloAnnulusErr n m R_disk R_2 B3c +
           egloCollarStripErr n R0 RB2 m R_disk B3c) :=
  (egloT2Hat_and_Sin_L1_le hn2 hM hRB2 hRB2R2 hR2n hD₀ hm1 hmn hRD1 hRDn hDc1 hDcn a isIm c₁ c₂ B₃).1

/-- **FINITE-`n` COORDINATE-2 FULL SINE `L¹` CANCELLATION (`egloT2Sin_L1_le`)**. -/
theorem egloT2Sin_L1_le {n R0 M_dir RB2 D₀ m R_disk R_2 D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hRB2R2 : RB2 ≤ R_2) (hR2n : R_2 ≤ n)
    (hD₀ : 0 < D₀) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (a : NonTrivCharIdx D₀)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    (∑ w ∈ paperRefinedCellPts hn R0 M_dir c₂,
      |∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
          band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut D₀ +
      (egloRange1NonResErr n m D₀ R_2 B3c +
       egloNearDiskErr n m R_disk B3c +
       egloAnnulusErr n m R_disk RB2 B3c +
       egloAnnulusErr n m R_disk R_2 B3c +
       egloCollarStripErr n R0 RB2 m R_disk B3c) :=
  (egloT2Hat_and_Sin_L1_le hn2 hM hRB2 hRB2R2 hR2n hD₀ hm1 hmn hRD1 hRDn hDc1 hDcn a false c₁ c₂ B₃).2

/-- **FINITE-`n` COORDINATE-1 CHARACTER `L¹` OSCILLATION (`egloT1Hat_L1_osc_le`)**:
    5-line corollary of `egloT2Hat_L1_osc_le` by swapping `c₁ ↔ c₂` via `band3CollinearPairsCos_swap`! -/
theorem egloT1Hat_L1_osc_le {n R0 M_dir RB2 D₀ m R_disk R_2 D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hRB2R2 : RB2 ≤ R_2) (hR2n : R_2 ≤ n)
    (hD₀ : 0 < D₀) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    (∑ ij : Fin m × Fin m,
      ∑ p ∈ microSubCellPts hn R0 M_dir hm1 ⟨c₁, ij.1, ij.2⟩,
        |(∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
            band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
         egloT1Hat hn R0 M_dir RB2 D₀ hm1 a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut D₀ +
      2 * (egloRange1NonResErr n m D₀ R_2 B3c +
           egloNearDiskErr n m R_disk B3c +
           egloAnnulusErr n m R_disk RB2 B3c +
           egloAnnulusErr n m R_disk R_2 B3c +
           egloCollarStripErr n R0 RB2 m R_disk B3c) := by
  intro hn B3c
  have hSwap : ∀ ij : Fin m × Fin m,
      egloT1Hat hn R0 M_dir RB2 D₀ hm1 a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ =
      egloT2Hat hn R0 M_dir RB2 D₀ hm1 a isIm c₂ ⟨c₁, ij.1, ij.2⟩ B₃ := fun ij => by
    unfold egloT1Hat egloT2Hat
    simp_rw [band3CollinearPairsCos_swap D₀ a RB2 _ (microSubCellPts hn R0 M_dir hm1 ⟨c₁, ij.1, ij.2⟩)
      (paperRefinedCellPts hn R0 M_dir c₂) true]
    rfl
  have hSwapPt : ∀ p : Fin n × Fin n,
      (∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) =
      ∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₂) {p} false := fun p =>
    Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairsCos_swap]; rfl
  simp_rw [hSwap, hSwapPt]
  exact egloT2Hat_L1_osc_le hn2 hM hRB2 hRB2R2 hR2n hD₀ hm1 hmn hRD1 hRDn hDc1 hDcn a isIm c₂ c₁ B₃

/-- **FINITE-`n` COORDINATE-1 FULL SINE `L¹` CANCELLATION (`egloT1Sin_L1_le`)**:
    5-line corollary of `egloT2Sin_L1_le` by swapping `c₁ ↔ c₂` via `band3CollinearPairsSin_swap`! -/
theorem egloT1Sin_L1_le {n R0 M_dir RB2 D₀ m R_disk R_2 D_cut : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hRB2R2 : RB2 ≤ R_2) (hR2n : R_2 ≤ n)
    (hD₀ : 0 < D₀) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hRD1 : 1 ≤ R_disk) (hRDn : R_disk ≤ n)
    (hDc1 : 1 ≤ D_cut) (hDcn : D_cut ≤ n)
    (a : NonTrivCharIdx D₀)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let B3c := (microSubCellPts hn R0 M_dir hm1 B₃).card
    (∑ p ∈ paperRefinedCellPts hn R0 M_dir c₁,
      |∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
          band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|) ≤
      egloMobiusErr n R0 RB2 m R_disk D_cut D₀ +
      (egloRange1NonResErr n m D₀ R_2 B3c +
       egloNearDiskErr n m R_disk B3c +
       egloAnnulusErr n m R_disk RB2 B3c +
       egloAnnulusErr n m R_disk R_2 B3c +
       egloCollarStripErr n R0 RB2 m R_disk B3c) := by
  intro hn B3c
  have hSwapPt : ∀ p : Fin n × Fin n,
      (∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) =
      ∑ v ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₂) {p} false := fun p =>
    Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairsSin_swap]; rfl
  simp_rw [hSwapPt]
  exact egloT2Sin_L1_le hn2 hM hRB2 hRB2R2 hR2n hD₀ hm1 hmn hRD1 hRDn hDc1 hDcn a c₂ c₁ B₃

/-! ### 5. Asymptotic Uniform Quantitative Bound (`exists_N_eglo_rs_osc_small`) -/

/-- Helper: `n ^ α → ∞` implies `∃ N, ∀ n ≥ N, B ≤ (n : ℝ) ^ α` for any `α > 0` and `B : ℝ`. -/
private lemma exists_nat_rpow_ge {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, B ≤ (n : ℝ) ^ α := by
  have hT : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  rcases Filter.eventually_atTop.mp (hT.eventually (Filter.eventually_ge_atTop B)) with ⟨N, hN⟩
  exact ⟨N, hN⟩

set_option maxHeartbeats 1200000 in
private lemma egloMobiusErr_rpow_le {n R0 RB2 m R_disk D_cut D₀ : ℕ} {η : ℝ}
    (hnPosR : (0 : ℝ) < (n : ℝ)) (hnGe1R : (1 : ℝ) ≤ (n : ℝ))
    (hEtaPos : 0 < η) (hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ))
    (hmHi : (m : ℝ) ≤ 2 * (n : ℝ) ^ (η / 3))
    (hLmLo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3) ≤ ((n / m + 1 : ℕ) : ℝ))
    (hDcLo : (1 / 2 : ℝ) * (n : ℝ) ^ (η / 6) ≤ (D_cut : ℝ))
    (hDcHi : (D_cut : ℝ) ≤ (n : ℝ) ^ (η / 6))
    (hKratHi : ((n / R_disk + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ ((0.085 : ℝ) * η))
    (hKmaxHi : ((n / RB2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η)) :
    let H : ℕ := Fintype.card (PaperBand1DirIdx R0) + 2
    egloMobiusErr n R0 RB2 m R_disk D_cut D₀ ≤
      (96 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) +
       192 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) + 26304) *
      (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m := by
  dsimp only
  set L_m : ℕ := n / m + 1
  set H : ℕ := Fintype.card (PaperBand1DirIdx R0) + 2
  set C_mob : ℝ := 96 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) +
      192 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) + 26304
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have h1Log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hRpowMono : ∀ {α β : ℝ}, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun h =>
    Real.rpow_le_rpow_of_exponent_le hnGe1R h
  have hScaleEq : egloRScale n m = ((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by
    unfold egloRScale egloScaleB; dsimp only [L_m]; push_cast; ring
  rw [hScaleEq]; unfold egloMobiusErr
  set K_ratR : ℝ := ((n / R_disk + 1 : ℕ) : ℝ)
  set K_maxR : ℝ := ((n / RB2 : ℕ) : ℝ)
  have hLm2Lo : (1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * (η / 3)) ≤ (L_m : ℝ) ^ 2 := by
    have h1 := mul_le_mul hLmLo hLmLo (by positivity) (by positivity)
    have hP : (n : ℝ) ^ (1 - η / 3) * (n : ℝ) ^ (1 - η / 3) = (n : ℝ) ^ (2 - 2 * (η / 3)) := by
      rw [← Real.rpow_add hnPosR]; congr 1; ring
    nlinarith
  have hT1 : 2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * K_maxR * (L_m : ℝ) * (1 + Real.log (n : ℝ)))) ≤
      96 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
    have hRatio : K_ratR * K_maxR ≤ 12 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (L_m : ℝ) := by
      have h1 : K_ratR * K_maxR ≤ (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (2 * (n : ℝ) ^ (1 - η)) :=
        mul_le_mul hKratHi hKmaxHi (Nat.cast_nonneg _) (by positivity)
      have h2 : (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (2 * (n : ℝ) ^ (1 - η)) = 6 * (n : ℝ) ^ (1 - (0.915 : ℝ) * η) := by
        rw [show (3 : ℝ) * (n : ℝ) ^ ((0.085 : ℝ) * η) * (2 * (n : ℝ) ^ (1 - η)) =
          6 * ((n : ℝ) ^ ((0.085 : ℝ) * η) * (n : ℝ) ^ (1 - η)) by ring, ← Real.rpow_add hnPosR]
        congr 2; ring
      have h3 : (n : ℝ) ^ (1 - (0.915 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3) := by
        rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hLmLo (by positivity : (0 : ℝ) ≤ 12 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
      linarith [show 12 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3)) =
        6 * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3)) by ring]
    have hC : 0 ≤ 4 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) * (L_m : ℝ) := by positivity
    have hA := mul_le_mul hRatio h1Log (by positivity) (by positivity)
    have hB := mul_le_mul_of_nonneg_left hA hC
    linarith [show 4 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) * (L_m : ℝ) * (K_ratR * K_maxR * (1 + Real.log (n : ℝ))) =
                2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * K_maxR * (L_m : ℝ) * (1 + Real.log (n : ℝ)))) by ring,
              show 4 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) * (L_m : ℝ) * (12 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (L_m : ℝ) * (2 * Real.log (n : ℝ))) =
                96 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  have hT2 : 2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * (((D₀ : ℝ) ^ 2) * (K_maxR ^ 2) * (D_cut : ℝ))) ≤
      192 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
    have hK2 : K_maxR ^ 2 ≤ 4 * (n : ℝ) ^ (2 - 2 * η) := by
      have h1 := mul_le_mul hKmaxHi hKmaxHi (Nat.cast_nonneg _) (by positivity)
      have hP : (n : ℝ) ^ (1 - η) * (n : ℝ) ^ (1 - η) = (n : ℝ) ^ (2 - 2 * η) := by
        rw [← Real.rpow_add hnPosR]; congr 1; ring
      nlinarith
    have hRatio : K_ratR * (K_maxR ^ 2) * (D_cut : ℝ) ≤ 48 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((L_m : ℝ) ^ 2) := by
      have h1 : K_ratR * (K_maxR ^ 2) * (D_cut : ℝ) ≤
          (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (4 * (n : ℝ) ^ (2 - 2 * η)) * (n : ℝ) ^ (η / 6) :=
        mul_le_mul (mul_le_mul hKratHi hK2 (sq_nonneg _) (by positivity)) hDcHi (Nat.cast_nonneg _) (by positivity)
      have h2 : (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (4 * (n : ℝ) ^ (2 - 2 * η)) * (n : ℝ) ^ (η / 6) =
          12 * (n : ℝ) ^ (2 - (2 - (0.085 : ℝ) - 1 / 6) * η) := by
        rw [show (3 : ℝ) * (n : ℝ) ^ ((0.085 : ℝ) * η) * (4 * (n : ℝ) ^ (2 - 2 * η)) * (n : ℝ) ^ (η / 6) =
          12 * ((n : ℝ) ^ ((0.085 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * η) * (n : ℝ) ^ (η / 6)) by ring,
          ← Real.rpow_add hnPosR, ← Real.rpow_add hnPosR]
        congr 2; ring
      have h3 : (n : ℝ) ^ (2 - (2 - (0.085 : ℝ) - 1 / 6) * η) ≤
          (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * (η / 3)) := by
        rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hLm2Lo (by positivity : (0 : ℝ) ≤ 48 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
      linarith [show 48 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * (η / 3))) =
        12 * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * (η / 3))) by ring]
    have hLogMul : (L_m : ℝ) ^ 2 ≤ Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by nlinarith [sq_nonneg (L_m : ℝ)]
    have hC : 0 ≤ 4 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) := by positivity
    have hA := mul_le_mul_of_nonneg_left (le_trans hRatio (mul_le_mul_of_nonneg_left hLogMul (by positivity))) hC
    linarith [show 4 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) * (K_ratR * (K_maxR ^ 2) * (D_cut : ℝ)) =
                2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * (((D₀ : ℝ) ^ 2) * (K_maxR ^ 2) * (D_cut : ℝ))) by ring,
              show 4 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) * (48 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2))) =
                192 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  have hT3 : 2 * K_ratR * (8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ))) ≤
      192 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
    have hRatio : K_ratR / (D_cut : ℝ) ≤ 6 * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
      have h1 : K_ratR / (D_cut : ℝ) ≤ (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) / ((1 / 2 : ℝ) * (n : ℝ) ^ (η / 6)) :=
        div_le_div₀ (by positivity) hKratHi (by positivity) hDcLo
      have h2 : (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) / ((1 / 2 : ℝ) * (n : ℝ) ^ (η / 6)) =
          6 * (n : ℝ) ^ ((0.085 : ℝ) * η - η / 6) := by
        rw [Real.rpow_sub hnPosR]; field_simp [(Real.rpow_pos_of_pos hnPosR _).ne']; ring
      have h3 : (n : ℝ) ^ ((0.085 : ℝ) * η - η / 6) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
      linarith
    have hA := mul_le_mul hRatio h1Log (by positivity) (by positivity)
    have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 16 * ((L_m : ℝ) ^ 2))
    linarith [show 16 * ((L_m : ℝ) ^ 2) * ((K_ratR / (D_cut : ℝ)) * (1 + Real.log (n : ℝ))) =
                2 * K_ratR * (8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ))) by ring,
              show 16 * ((L_m : ℝ) ^ 2) * (6 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (2 * Real.log (n : ℝ))) =
                192 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  have hT4 : 2 * K_ratR * (32 * (m : ℝ) * K_maxR * (L_m : ℝ)) ≤
      1536 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
    have hRatio : K_ratR * (m : ℝ) * K_maxR ≤ 24 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (L_m : ℝ) := by
      have h1 : K_ratR * (m : ℝ) * K_maxR ≤
          (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (2 * (n : ℝ) ^ (η / 3)) * (2 * (n : ℝ) ^ (1 - η)) :=
        mul_le_mul (mul_le_mul hKratHi hmHi (Nat.cast_nonneg _) (by positivity)) hKmaxHi (Nat.cast_nonneg _) (by positivity)
      have h2 : (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (2 * (n : ℝ) ^ (η / 3)) * (2 * (n : ℝ) ^ (1 - η)) =
          12 * (n : ℝ) ^ (1 - (1 - (0.085 : ℝ) - 1 / 3) * η) := by
        rw [show (3 : ℝ) * (n : ℝ) ^ ((0.085 : ℝ) * η) * (2 * (n : ℝ) ^ (η / 3)) * (2 * (n : ℝ) ^ (1 - η)) =
          12 * ((n : ℝ) ^ ((0.085 : ℝ) * η) * (n : ℝ) ^ (η / 3) * (n : ℝ) ^ (1 - η)) by ring,
          ← Real.rpow_add hnPosR, ← Real.rpow_add hnPosR]
        congr 2; ring
      have h3 : (n : ℝ) ^ (1 - (1 - (0.085 : ℝ) - 1 / 3) * η) ≤
          (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3) := by
        rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hLmLo (by positivity : (0 : ℝ) ≤ 24 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
      linarith [show 24 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3)) =
        12 * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3)) by ring]
    have hLogMul : (L_m : ℝ) ^ 2 ≤ Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by nlinarith [sq_nonneg (L_m : ℝ)]
    have hA := mul_le_mul_of_nonneg_left hRatio (by positivity : (0 : ℝ) ≤ 64 * (L_m : ℝ))
    have hB := mul_le_mul_of_nonneg_left hLogMul (by positivity : (0 : ℝ) ≤ 1536 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
    linarith [show 64 * (L_m : ℝ) * (K_ratR * (m : ℝ) * K_maxR) = 2 * K_ratR * (32 * (m : ℝ) * K_maxR * (L_m : ℝ)) by ring,
              show 64 * (L_m : ℝ) * (24 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (L_m : ℝ)) =
                1536 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((L_m : ℝ) ^ 2) by ring]
  have hT5 : 2 * K_ratR * (64 * ((m : ℝ) ^ 2) * (K_maxR ^ 2)) ≤
      24576 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
    have hm2 : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 * (η / 3)) := by
      have h1 := mul_le_mul hmHi hmHi (Nat.cast_nonneg _) (by positivity)
      have hP : (n : ℝ) ^ (η / 3) * (n : ℝ) ^ (η / 3) = (n : ℝ) ^ (2 * (η / 3)) := by
        rw [← Real.rpow_add hnPosR]; congr 1; ring
      nlinarith
    have hK2 : K_maxR ^ 2 ≤ 4 * (n : ℝ) ^ (2 - 2 * η) := by
      have h1 := mul_le_mul hKmaxHi hKmaxHi (Nat.cast_nonneg _) (by positivity)
      have hP : (n : ℝ) ^ (1 - η) * (n : ℝ) ^ (1 - η) = (n : ℝ) ^ (2 - 2 * η) := by
        rw [← Real.rpow_add hnPosR]; congr 1; ring
      nlinarith
    have hRatio : K_ratR * ((m : ℝ) ^ 2) * (K_maxR ^ 2) ≤ 192 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((L_m : ℝ) ^ 2) := by
      have h1 : K_ratR * ((m : ℝ) ^ 2) * (K_maxR ^ 2) ≤
          (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (4 * (n : ℝ) ^ (2 * (η / 3))) * (4 * (n : ℝ) ^ (2 - 2 * η)) :=
        mul_le_mul (mul_le_mul hKratHi hm2 (sq_nonneg _) (by positivity)) hK2 (sq_nonneg _) (by positivity)
      have h2 : (3 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (4 * (n : ℝ) ^ (2 * (η / 3))) * (4 * (n : ℝ) ^ (2 - 2 * η)) =
          48 * (n : ℝ) ^ (2 - (2 - (0.085 : ℝ) - 2 / 3) * η) := by
        rw [show (3 : ℝ) * (n : ℝ) ^ ((0.085 : ℝ) * η) * (4 * (n : ℝ) ^ (2 * (η / 3))) * (4 * (n : ℝ) ^ (2 - 2 * η)) =
          48 * ((n : ℝ) ^ ((0.085 : ℝ) * η) * (n : ℝ) ^ (2 * (η / 3)) * (n : ℝ) ^ (2 - 2 * η)) by ring,
          ← Real.rpow_add hnPosR, ← Real.rpow_add hnPosR]
        congr 2; ring
      have h3 : (n : ℝ) ^ (2 - (2 - (0.085 : ℝ) - 2 / 3) * η) ≤
          (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * (η / 3)) := by
        rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hLm2Lo (by positivity : (0 : ℝ) ≤ 192 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
      linarith [show 192 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * (η / 3))) =
        48 * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * (η / 3))) by ring]
    have hLogMul : (L_m : ℝ) ^ 2 ≤ Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by nlinarith [sq_nonneg (L_m : ℝ)]
    have hA := mul_le_mul_of_nonneg_left (le_trans hRatio (mul_le_mul_of_nonneg_left hLogMul (by positivity)))
      (by norm_num : (0 : ℝ) ≤ 128)
    linarith [show 128 * (K_ratR * ((m : ℝ) ^ 2) * (K_maxR ^ 2)) = 2 * K_ratR * (64 * ((m : ℝ) ^ 2) * (K_maxR ^ 2)) by ring,
              show 128 * (192 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2))) =
                24576 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  have hInnerSum : 2 * K_ratR * (
      2 * ((2 + 10 * H : ℕ) : ℝ) *
        ((D₀ : ℝ) * K_maxR * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
         ((D₀ : ℝ) ^ 2) * (K_maxR ^ 2) * (D_cut : ℝ)) +
      8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) +
      32 * (m : ℝ) * K_maxR * (L_m : ℝ) +
      64 * ((m : ℝ) ^ 2) * (K_maxR ^ 2)) ≤
      C_mob * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
    dsimp only [C_mob]
    linarith [show 2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * K_maxR * (L_m : ℝ) * (1 + Real.log (n : ℝ)) +
          ((D₀ : ℝ) ^ 2) * (K_maxR ^ 2) * (D_cut : ℝ)) +
        8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ)) +
        32 * (m : ℝ) * K_maxR * (L_m : ℝ) + 64 * ((m : ℝ) ^ 2) * (K_maxR ^ 2)) =
        2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * K_maxR * (L_m : ℝ) * (1 + Real.log (n : ℝ)))) +
        2 * K_ratR * (2 * ((2 + 10 * H : ℕ) : ℝ) * (((D₀ : ℝ) ^ 2) * (K_maxR ^ 2) * (D_cut : ℝ))) +
        2 * K_ratR * (8 * (((L_m : ℝ) ^ 2) / (D_cut : ℝ)) * (1 + Real.log (n : ℝ))) +
        2 * K_ratR * (32 * (m : ℝ) * K_maxR * (L_m : ℝ)) +
        2 * K_ratR * (64 * ((m : ℝ) ^ 2) * (K_maxR ^ 2)) by ring]
  have hMulN2 := mul_le_mul_of_nonneg_left hInnerSum (sq_nonneg (n : ℝ))
  linarith [show ((n : ℝ) ^ 2) * (C_mob * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2))) =
              C_mob * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]

set_option maxHeartbeats 1200000 in
private lemma egloCollarStripErr_rpow_le {n R0 RB2 m R_disk B3c : ℕ} {η : ℝ}
    (hnPosR : (0 : ℝ) < (n : ℝ)) (hnGe1R : (1 : ℝ) ≤ (n : ℝ))
    (hEtaPos : 0 < η) (hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ))
    (hPow64 : (64 : ℝ) ≤ (n : ℝ) ^ ((0.075 : ℝ) * η))
    (hRBLo : (n : ℝ) ^ η / 2 ≤ (RB2 : ℝ))
    (hLmHi : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η / 3))
    (hKratHi : ((n / R_disk + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ ((0.085 : ℝ) * η))
    (hB3cLe : (B3c : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) ^ 2) :
    egloCollarStripErr n R0 RB2 m R_disk B3c ≤
      ((4 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) * 6792) *
      (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m := by
  set L_m : ℕ := n / m + 1
  set D : ℕ := Fintype.card (PaperBand1DirIdx R0)
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have h1Log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hRpowMono : ∀ {α β : ℝ}, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun h =>
    Real.rpow_le_rpow_of_exponent_le hnGe1R h
  have hPow027 : (64 : ℝ) ≤ (n : ℝ) ^ ((0.24 : ℝ) * η) := le_trans hPow64 (hRpowMono (by linarith))
  have hScaleEq : egloRScale n m = ((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by
    unfold egloRScale egloScaleB; dsimp only [L_m]; push_cast; ring
  rw [hScaleEq]; unfold egloCollarStripErr
  set L_col : ℕ := (1 + 2 * (n / R_disk + 1)) * L_m
  set m_col : ℕ := max 1 (n / max 1 (2 * L_col))
  set s : ℝ := Real.sqrt (m_col : ℝ)
  have hLcolHi : (L_col : ℝ) ≤ 14 * (n : ℝ) ^ (1 - (0.24 : ℝ) * η) := by
    have h1 : ((1 + 2 * (n / R_disk + 1) : ℕ) : ℝ) ≤ 7 * (n : ℝ) ^ ((0.085 : ℝ) * η) := by
      have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((0.085 : ℝ) * η) := le_trans (by norm_num) (le_trans hPow64 (hRpowMono (by linarith)))
      have hK := hKratHi
      push_cast at hK ⊢; linarith
    have h2 : (L_col : ℝ) = ((1 + 2 * (n / R_disk + 1) : ℕ) : ℝ) * (L_m : ℝ) := by dsimp only [L_col]; push_cast; rfl
    have h3 : (L_col : ℝ) ≤ (7 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (2 * (n : ℝ) ^ (1 - η / 3)) := by
      rw [h2]; exact mul_le_mul h1 hLmHi (Nat.cast_nonneg _) (by positivity)
    have h4 : (7 * (n : ℝ) ^ ((0.085 : ℝ) * η)) * (2 * (n : ℝ) ^ (1 - η / 3)) = 14 * (n : ℝ) ^ (1 - (1 / 3 - (0.085 : ℝ)) * η) := by
      rw [show (7 : ℝ) * (n : ℝ) ^ ((0.085 : ℝ) * η) * (2 * (n : ℝ) ^ (1 - η / 3)) =
        14 * ((n : ℝ) ^ ((0.085 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3)) by ring, ← Real.rpow_add hnPosR]
      congr 2; ring
    have h5 : (n : ℝ) ^ (1 - (1 / 3 - (0.085 : ℝ)) * η) ≤ (n : ℝ) ^ (1 - (0.24 : ℝ) * η) := hRpowMono (by linarith)
    linarith
  have h2LcolPos : 1 ≤ 2 * L_col := by
    have hLm1 : 1 ≤ L_m := Nat.succ_pos _
    have hA : 1 ≤ 1 + 2 * (n / R_disk + 1) := by omega
    have hMul : 1 ≤ L_col := by dsimp only [L_col]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have h2LcolLeHalf : 2 * (L_col : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : 56 * (n : ℝ) ^ (1 - (0.24 : ℝ) * η) ≤ (n : ℝ) := by
      have hP : (n : ℝ) ^ (1 - (0.24 : ℝ) * η) * (n : ℝ) ^ ((0.24 : ℝ) * η) = (n : ℝ) := by
        rw [← Real.rpow_add hnPosR]; ring_nf; exact Real.rpow_one _
      nlinarith [Real.rpow_pos_of_pos hnPosR (1 - (0.24 : ℝ) * η)]
    linarith
  have hmColEq : m_col = n / (2 * L_col) := by
    dsimp only [m_col]
    rw [max_eq_right h2LcolPos]
    have hGe1 : 1 ≤ n / (2 * L_col) := (Nat.le_div_iff_mul_le h2LcolPos).mpr (by
      rw [one_mul]
      have : ((2 * L_col : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this)
    exact max_eq_right hGe1
  have hProdLeN : ((2 * L_col : ℕ) : ℝ) * (m_col : ℝ) ≤ (n : ℝ) := by
    rw [hmColEq]
    have : (2 * L_col) * (n / (2 * L_col)) ≤ n := Nat.mul_div_le n (2 * L_col)
    exact_mod_cast this
  have hmColLo : (1 / 64 : ℝ) * (n : ℝ) ^ ((0.24 : ℝ) * η) ≤ (m_col : ℝ) := by
    have hDivGe : (n : ℝ) / (2 * (L_col : ℝ)) - 1 ≤ (m_col : ℝ) := by
      rw [hmColEq]
      have hdm := Nat.div_add_mod n (2 * L_col)
      have hrm := Nat.mod_lt n h2LcolPos
      have hNat : n ≤ (n / (2 * L_col) + 1) * (2 * L_col) := by nlinarith
      have hR : (n : ℝ) ≤ (((n / (2 * L_col) : ℕ) : ℝ) + 1) * (2 * (L_col : ℝ)) := by exact_mod_cast hNat
      have h2Pos : (0 : ℝ) < 2 * (L_col : ℝ) := by positivity
      have := (div_le_iff₀ h2Pos).mpr hR
      linarith
    have hQuot : (1 / 28 : ℝ) * (n : ℝ) ^ ((0.24 : ℝ) * η) ≤ (n : ℝ) / (2 * (L_col : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hP : (n : ℝ) ^ ((0.24 : ℝ) * η) * (n : ℝ) ^ (1 - (0.24 : ℝ) * η) = (n : ℝ) := by
        rw [← Real.rpow_add hnPosR]; ring_nf; exact Real.rpow_one _
      have h1 := mul_le_mul_of_nonneg_left (show 2 * (L_col : ℝ) ≤ 28 * (n : ℝ) ^ (1 - (0.24 : ℝ) * η) by linarith)
        (by positivity : (0 : ℝ) ≤ (1 / 28 : ℝ) * (n : ℝ) ^ ((0.24 : ℝ) * η))
      linarith [show (1 / 28 : ℝ) * (n : ℝ) ^ ((0.24 : ℝ) * η) * (28 * (n : ℝ) ^ (1 - (0.24 : ℝ) * η)) = (n : ℝ) by linarith [hP]]
    linarith
  have hsPos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (le_max_left 1 _))
  have hsLo : (1 / 8 : ℝ) * (n : ℝ) ^ ((0.12 : ℝ) * η) ≤ s := by
    have hSq : ((1 / 8 : ℝ) * (n : ℝ) ^ ((0.12 : ℝ) * η)) ^ 2 ≤ (m_col : ℝ) := by
      have hP : ((n : ℝ) ^ ((0.12 : ℝ) * η)) ^ 2 = (n : ℝ) ^ ((0.24 : ℝ) * η) := by
        rw [sq, ← Real.rpow_add hnPosR]; congr 1; ring
      nlinarith
    have := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (by positivity)] at this
  have h2LnS : ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s ≤ ((n : ℝ) ^ 2) / s := by
    have hsSq : s * s = (m_col : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [le_div_iff₀ hsPos]
    have h1 : ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * s = (((2 * L_col : ℕ) : ℝ) * (m_col : ℝ)) * (n : ℝ) := by
      rw [mul_assoc, hsSq]; ring
    rw [h1, sq]; exact mul_le_mul_of_nonneg_right hProdLeN hnPosR.le
  have hInvS : 1 / s ≤ 8 * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
    have h1 : 1 / s ≤ 1 / ((1 / 8 : ℝ) * (n : ℝ) ^ ((0.12 : ℝ) * η)) :=
      one_div_le_one_div_of_le (by positivity) hsLo
    have h2 : 1 / ((1 / 8 : ℝ) * (n : ℝ) ^ ((0.12 : ℝ) * η)) = 8 * (n : ℝ) ^ (-(0.12 : ℝ) * η) := by
      rw [show -(0.12 : ℝ) * η = -((0.12 : ℝ) * η) by ring, Real.rpow_neg hnPosR.le]
      field_simp [(Real.rpow_pos_of_pos hnPosR _).ne']
    have h3 : (n : ℝ) ^ (-(0.12 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
    linarith
  have hInvRB : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
    have h1 : 1 / (RB2 : ℝ) ≤ 1 / ((n : ℝ) ^ η / 2) :=
      one_div_le_one_div_of_le (by positivity) hRBLo
    have h2 : 1 / ((n : ℝ) ^ η / 2) = 2 * (n : ℝ) ^ (-η) := by
      rw [Real.rpow_neg hnPosR.le]; field_simp [(Real.rpow_pos_of_pos hnPosR η).ne']
    have h3 : (n : ℝ) ^ (-η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
    linarith
  have hBracket : 20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s +
      100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
      300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
      36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) ≤
      6792 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
    have hA : 20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s ≤ 20 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
      have h1 : ((n : ℝ) ^ 2) / s ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) hsPos.le
      have h2 : 20 * (((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s) ≤ 20 * (((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s) :=
        mul_le_mul_of_nonneg_left (le_trans h2LnS h1) (by norm_num)
      linarith [show 20 * (((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s) = 20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s by ring,
                show 20 * (((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s) = 20 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s by ring]
    have hB : 100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) ≤
        100 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
      have h1 := mul_le_mul_of_nonneg_right h2LnS (by positivity : 0 ≤ 1 + Real.log (n : ℝ))
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 100)
      linarith [show 100 * (((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ))) =
                  100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) by ring,
                show 100 * ((((n : ℝ) ^ 2) / s) * (1 + Real.log (n : ℝ))) =
                  100 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s by ring]
    have hC : 420 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s ≤
        6720 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
      have h1 := mul_le_mul h1Log hInvS (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 420 * ((n : ℝ) ^ 2))
      linarith [show 420 * ((n : ℝ) ^ 2) * ((1 + Real.log (n : ℝ)) * (1 / s)) =
                  420 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s by ring,
                show 420 * ((n : ℝ) ^ 2) * (2 * Real.log (n : ℝ) * (8 * (n : ℝ) ^ (-(0.075 : ℝ) * η))) =
                  6720 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) by ring]
    have hD' : 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) ≤
        72 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hInvRB (by positivity : (0 : ℝ) ≤ 36 * ((n : ℝ) ^ 2))
      have h2 : ((n : ℝ) ^ 2) ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by nlinarith [sq_nonneg (n : ℝ)]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 72 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
      linarith [show 36 * ((n : ℝ) ^ 2) * (1 / (RB2 : ℝ)) = 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) by ring,
                show 36 * ((n : ℝ) ^ 2) * (2 * (n : ℝ) ^ (-(0.075 : ℝ) * η)) =
                  72 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((n : ℝ) ^ 2) by ring]
    have hSum420 : 20 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
        100 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
        300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s =
        420 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by ring
    linarith
  have hProd := mul_le_mul hB3cLe hBracket (by positivity) (by positivity)
  have hM' := mul_le_mul_of_nonneg_left hProd (by positivity : (0 : ℝ) ≤ 4 + 2 * (D : ℝ))
  linarith [show (4 + 2 * (D : ℝ)) * ((B3c : ℝ) * (20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s +
                100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
                300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ))) =
              (B3c : ℝ) * (4 + 2 * (D : ℝ)) * (20 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s +
                100 * ((2 * L_col : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
                300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) by ring,
            show (4 + 2 * (D : ℝ)) * (((L_m : ℝ) ^ 2) * (6792 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))) =
              ((4 + 2 * (D : ℝ)) * 6792) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]

set_option maxHeartbeats 2400000 in
/-- **POWER-DECAY MASTER ASYMPTOTIC OSCILLATION THEOREM (`exists_N_eglo_rs_osc_rpow`)**:
    Gives uniform explicit `(n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)` decay for all 6 micro-cell
    `L¹` oscillation / sine norms (against `egloRScale n m`) and `egloT3` pointwise
    oscillation (against `n² log n`), needed by `ConcreteGloRSTail.lean` to crush all
    polylogarithmic `L^A` factors via the deterministic weighted open-site supermartingale. -/
theorem exists_N_eglo_rs_osc_rpow (p : ScheduleBase) (hEtaPos : 0 < p.eta1) (hEtaLe : p.eta1 ≤ 1 / 4)
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hD₀ : 0 < D₀)
    (RB2 : ℕ → ℕ) (N_rb : ℕ)
    (hRB2Band : ∀ n ≥ N_rb, (n : ℝ) ^ p.eta1 / 2 ≤ (RB2 n : ℝ) ∧ (RB2 n : ℝ) ≤ (n : ℝ) ^ p.eta1) :
    ∃ N_osc : ℕ, ∀ n ≥ N_osc, ∀ (hn : 0 < n),
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let δ_pow : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      ∀ (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 m),
        (∑ ij : Fin m × Fin m,
          ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} : ℝ)) -
             egloT2 hn p.R0 M_dir (RB2 n) hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∑ ij : Fin m × Fin m,
          ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs (RB2 n) v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) -
             egloT1 hn p.R0 M_dir (RB2 n) hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
          (∑ ij : Fin m × Fin m,
            ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
               egloT2Hat hn p.R0 M_dir (RB2 n) D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ ij : Fin m × Fin m,
            ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a (RB2 n) v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
               egloT1Hat hn p.R0 M_dir (RB2 n) D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ w ∈ paperRefinedCellPts hn p.R0 M_dir c₂,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false|) ≤
            δ_pow * egloRScale n m ∧
          (∑ q ∈ paperRefinedCellPts hn p.R0 M_dir c₁,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a (RB2 n) v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true|) ≤
            δ_pow * egloRScale n m) ∧
        (∀ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
          |(band3CollinearPairs (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁)
              (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) -
            egloT3 hn p.R0 M_dir (RB2 n) hm c₁ c₂ B₃| ≤
            δ_pow * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
  set η : ℝ := p.eta1
  set D : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  set H : ℕ := D + 2
  set C_mob : ℝ := 96 * ((2 + 10 * H : ℕ) : ℝ) * (D₀ : ℝ) +
      192 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) ^ 2) + 26304
  set C_err : ℝ := 1752 * (D₀ : ℝ) + 10680 + (4 + 2 * (D : ℝ)) * 6792
  set C_t3 : ℝ := (8 + 4 * (D : ℝ)) * 1152
  set C_all : ℝ := max (C_mob + 2 * C_err) C_t3 + 1
  have hCallPos : 0 < C_all := by dsimp only [C_all, C_mob, C_err, C_t3]; positivity
  -- Threshold for `n ^ (0.01 * η) ≥ max 64 C_all`, giving `C_all * n ^ (-0.05 * η) ≤ n ^ (-0.04 * η)`!
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_ge (show (0 : ℝ) < (0.01 : ℝ) * η by positivity) (max 64 C_all)
  refine ⟨max (max N_rb N1) 16, fun n hnGe hn => ?_⟩
  intro m hm δ_pow c₁ c₂ B₃
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnGe
  have hn2 : 2 ≤ n := by omega
  have hnRb : N_rb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnPosR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn16 : (16 : ℝ) ≤ (n : ℝ))
    have := Real.log_le_log (Real.exp_pos 1) hE
    rwa [Real.log_exp] at this
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have h1Log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hRpowMono : ∀ {α β : ℝ}, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun h =>
    Real.rpow_le_rpow_of_exponent_le hnGe1R h
  have hPowBase : max 64 C_all ≤ (n : ℝ) ^ ((0.01 : ℝ) * η) := hN1 n hnN1
  have hPow64 : (64 : ℝ) ≤ (n : ℝ) ^ ((0.075 : ℝ) * η) :=
    le_trans (le_trans (le_max_left _ _) hPowBase) (hRpowMono (by linarith))
  have hPowEps : C_all * (n : ℝ) ^ (-(0.075 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.065 : ℝ) * η) := by
    have h1 : C_all ≤ (n : ℝ) ^ ((0.01 : ℝ) * η) := le_trans (le_max_right _ _) hPowBase
    have hM' := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPosR.le (-(0.075 : ℝ) * η))
    have hP : (n : ℝ) ^ ((0.01 : ℝ) * η) * (n : ℝ) ^ (-(0.075 : ℝ) * η) = (n : ℝ) ^ (-(0.065 : ℝ) * η) := by
      rw [← Real.rpow_add hnPosR]; congr 1; ring
    linarith
  -- Useful power comparisons against `64 ≤ n ^ (0.05 * η)`:
  have hPowEta6 : (64 : ℝ) ≤ (n : ℝ) ^ (η / 6) := le_trans hPow64 (hRpowMono (by linarith))
  have hPowEta3 : (64 : ℝ) ≤ (n : ℝ) ^ (η / 3) := le_trans hPow64 (hRpowMono (by linarith))
  have hPowEta : (64 : ℝ) ≤ (n : ℝ) ^ η := le_trans hPow64 (hRpowMono (by linarith))
  have hPow027 : (64 : ℝ) ≤ (n : ℝ) ^ ((0.24 : ℝ) * η) := le_trans hPow64 (hRpowMono (by linarith))
  have hPowHalf : (64 : ℝ) ≤ (n : ℝ) ^ (1 - (1.5 : ℝ) * η) := le_trans hPow64 (hRpowMono (by linarith))
  -- Bounds on `RB2 n`:
  have hRB := hRB2Band n hnRb
  have hRB2Pos : 1 ≤ RB2 n := by
    have : (1 : ℝ) ≤ (RB2 n : ℝ) := by linarith
    exact_mod_cast this
  have hRB2n : RB2 n ≤ n := by
    have : (RB2 n : ℝ) ≤ (n : ℝ) := le_trans hRB.2 (by simpa [Real.rpow_one] using hRpowMono (show η ≤ 1 by linarith))
    exact_mod_cast this
  -- Bounds on `m = egloMicroGridM p n`:
  have hmLo : (n : ℝ) ^ (η / 3) ≤ (m : ℝ) := by
    dsimp only [m, egloMicroGridM]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hmHi : (m : ℝ) ≤ 2 * (n : ℝ) ^ (η / 3) := by
    dsimp only [m, egloMicroGridM]
    have hCeilLt : (Nat.ceil ((n : ℝ) ^ (η / 3)) : ℝ) < (n : ℝ) ^ (η / 3) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hnPosR.le _)
    have hGe1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (η / 3)) :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.le_ceil ((n : ℝ) ^ (η / 3)); rw [h0] at this; norm_num at this; linarith)
    rw [max_eq_right hGe1]; linarith
  have hmn : m ≤ n := by
    have h2Le : (2 : ℝ) * (n : ℝ) ^ (η / 3) ≤ (n : ℝ) := by
      have h1 : (n : ℝ) ^ (1 - η / 3) ≥ 64 := le_trans hPow64 (hRpowMono (by linarith))
      have hMul : (n : ℝ) ^ (η / 3) * (n : ℝ) ^ (1 - η / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hnPosR]; norm_num
      nlinarith [Real.rpow_pos_of_pos hnPosR (η / 3)]
    exact_mod_cast le_trans hmHi h2Le
  -- Bounds on `L_m = n / m + 1`:
  set L_m : ℕ := n / m + 1
  have hLmLo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3) ≤ (L_m : ℝ) := by
    have hDiv : (n : ℝ) / (m : ℝ) ≤ (L_m : ℝ) := by
      dsimp only [L_m]
      have hdm := Nat.div_add_mod n m
      have hrm := Nat.mod_lt n hm
      have hNat : n ≤ (n / m + 1) * m := by nlinarith
      have hR : (n : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hNat
      exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr hR
    have hMdiv : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
      have hProd : (n : ℝ) ^ (1 - η / 3) * (n : ℝ) ^ (η / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hnPosR]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hmHi (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3))
      linarith [show (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3) * (2 * (n : ℝ) ^ (η / 3)) = (n : ℝ) by linarith [hProd]]
    linarith
  have hLmHi : (L_m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η / 3) := by
    have hDiv : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - η / 3) := by
      have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
      have h2 : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ (η / 3) :=
        div_le_div_of_nonneg_left hnPosR.le (Real.rpow_pos_of_pos hnPosR _) hmLo
      have h3 : (n : ℝ) / (n : ℝ) ^ (η / 3) = (n : ℝ) ^ (1 - η / 3) := by
        rw [Real.rpow_sub hnPosR, Real.rpow_one]
      linarith
    have h1Le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - η / 3) := le_trans (by norm_num) (le_trans hPow64 (hRpowMono (by linarith)))
    dsimp only [L_m]; push_cast; linarith
  have hLmPos : (0 : ℝ) < (L_m : ℝ) := by dsimp only [L_m]; exact Nat.cast_pos.mpr (Nat.succ_pos _)
  have hScaleEq : egloRScale n m = ((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by
    unfold egloRScale egloScaleB; dsimp only [L_m]; push_cast; ring
  have hScalePos : 0 < egloRScale n m := egloRScale_pos hn2 m
  -- Choose `R_disk`, `R_2`, `D_cut`!
  set R_disk : ℕ := Nat.floor ((n : ℝ) ^ (1 - (0.085 : ℝ) * η))
  set R_2 : ℕ := Nat.floor ((n : ℝ) ^ (1 - (0.50 : ℝ) * η))
  set D_cut : ℕ := Nat.floor ((n : ℝ) ^ (η / 6))
  have hRDLo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.085 : ℝ) * η) ≤ (R_disk : ℝ) := by
    have h1 : (n : ℝ) ^ (1 - (0.085 : ℝ) * η) - 1 < (R_disk : ℝ) := Nat.sub_one_lt_floor _
    have hGe : (64 : ℝ) ≤ (n : ℝ) ^ (1 - (0.085 : ℝ) * η) := le_trans hPow64 (hRpowMono (by linarith))
    linarith
  have hRDHi : (R_disk : ℝ) ≤ (n : ℝ) ^ (1 - (0.085 : ℝ) * η) := Nat.floor_le (Real.rpow_nonneg hnPosR.le _)
  have hRD1 : 1 ≤ R_disk := by
    have hGe : (64 : ℝ) ≤ (n : ℝ) ^ (1 - (0.085 : ℝ) * η) := le_trans hPow64 (hRpowMono (by linarith))
    have : (1 : ℝ) ≤ (R_disk : ℝ) := by linarith
    exact_mod_cast this
  have hRDn : R_disk ≤ n := by
    have : (R_disk : ℝ) ≤ (n : ℝ) := le_trans hRDHi (by simpa [Real.rpow_one] using hRpowMono (by linarith : 1 - (0.085 : ℝ) * η ≤ 1))
    exact_mod_cast this
  have hR2Lo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.50 : ℝ) * η) ≤ (R_2 : ℝ) := by
    have h1 : (n : ℝ) ^ (1 - (0.50 : ℝ) * η) - 1 < (R_2 : ℝ) := Nat.sub_one_lt_floor _
    have hGe : (64 : ℝ) ≤ (n : ℝ) ^ (1 - (0.50 : ℝ) * η) := le_trans hPow64 (hRpowMono (by linarith))
    linarith
  have hR2Hi : (R_2 : ℝ) ≤ (n : ℝ) ^ (1 - (0.50 : ℝ) * η) := Nat.floor_le (Real.rpow_nonneg hnPosR.le _)
  have hRB2R2 : RB2 n ≤ R_2 := by
    have h1 : (n : ℝ) ^ η ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.50 : ℝ) * η) := by
      have hMul : (n : ℝ) ^ η * (n : ℝ) ^ (1 - (1.5 : ℝ) * η) = (n : ℝ) ^ (1 - (0.50 : ℝ) * η) := by
        rw [← Real.rpow_add hnPosR]; congr 1; ring
      nlinarith [Real.rpow_pos_of_pos hnPosR η]
    exact_mod_cast le_trans hRB.2 (le_trans h1 hR2Lo)
  have hR2n : R_2 ≤ n := by
    have : (R_2 : ℝ) ≤ (n : ℝ) := le_trans hR2Hi (by simpa [Real.rpow_one] using hRpowMono (by linarith : 1 - (0.50 : ℝ) * η ≤ 1))
    exact_mod_cast this
  have hDcLo : (1 / 2 : ℝ) * (n : ℝ) ^ (η / 6) ≤ (D_cut : ℝ) := by
    have h1 : (n : ℝ) ^ (η / 6) - 1 < (D_cut : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hDcHi : (D_cut : ℝ) ≤ (n : ℝ) ^ (η / 6) := Nat.floor_le (Real.rpow_nonneg hnPosR.le _)
  have hDc1 : 1 ≤ D_cut := by
    have : (1 : ℝ) ≤ (D_cut : ℝ) := by linarith
    exact_mod_cast this
  have hDcn : D_cut ≤ n := by
    have : (D_cut : ℝ) ≤ (n : ℝ) := le_trans hDcHi (by simpa [Real.rpow_one] using hRpowMono (by linarith : η / 6 ≤ 1))
    exact_mod_cast this
  -- Derived bounds on `K_rat = n / R_disk + 1`, `K_max = n / RB2 n`, `B3c`:
  have hKratHi : ((n / R_disk + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ ((0.085 : ℝ) * η) := by
    have hDiv : ((n / R_disk : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((0.085 : ℝ) * η) := by
      have h1 : ((n / R_disk : ℕ) : ℝ) ≤ (n : ℝ) / (R_disk : ℝ) := Nat.cast_div_le
      have h2 : (n : ℝ) / (R_disk : ℝ) ≤ (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.085 : ℝ) * η)) :=
        div_le_div_of_nonneg_left hnPosR.le (by positivity) hRDLo
      have h3 : (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.085 : ℝ) * η)) = 2 * (n : ℝ) ^ ((0.085 : ℝ) * η) := by
        have hP : (n : ℝ) ^ ((0.085 : ℝ) * η) * (n : ℝ) ^ (1 - (0.085 : ℝ) * η) = (n : ℝ) := by
          rw [← Real.rpow_add hnPosR]; ring_nf; exact Real.rpow_one _
        field_simp [(Real.rpow_pos_of_pos hnPosR _).ne']
        linarith
      linarith
    have h1Le : (1 : ℝ) ≤ (n : ℝ) ^ ((0.085 : ℝ) * η) := le_trans (by norm_num) (le_trans hPow64 (hRpowMono (by linarith)))
    push_cast; linarith
  have hKmaxHi : ((n / RB2 n : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) := by
    have h1 : ((n / RB2 n : ℕ) : ℝ) ≤ (n : ℝ) / (RB2 n : ℝ) := Nat.cast_div_le
    have h2 : (n : ℝ) / (RB2 n : ℝ) ≤ (n : ℝ) / ((n : ℝ) ^ η / 2) :=
      div_le_div_of_nonneg_left hnPosR.le (by positivity) hRB.1
    have h3 : (n : ℝ) / ((n : ℝ) ^ η / 2) = 2 * (n : ℝ) ^ (1 - η) := by
      have hP : (n : ℝ) ^ (1 - η) * (n : ℝ) ^ η = (n : ℝ) := by
        rw [← Real.rpow_add hnPosR]; ring_nf; exact Real.rpow_one _
      field_simp [(Real.rpow_pos_of_pos hnPosR η).ne']
      linarith
    linarith
  set B3c : ℕ := (microSubCellPts hn p.R0 M_dir hm B₃).card
  have hB3cLe : (B3c : ℝ) ≤ (L_m : ℝ) ^ 2 := by
    have h := microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B₃
    unfold egloScaleB at h; dsimp only [B3c, L_m]; exact_mod_cast h
  -- Bound EACH of the 5 error components as `≤ C_i * n ^ (-0.075 * η) * egloRScale n m`!
  -- (1) `egloMobiusErr ≤ C_mob * n ^ (-0.075 * η) * egloRScale n m`
  have hMobBd : egloMobiusErr n p.R0 (RB2 n) m R_disk D_cut D₀ ≤
      C_mob * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m :=
    egloMobiusErr_rpow_le hnPosR hnGe1R hEtaPos hLogGe1 hmHi hLmLo hDcLo hDcHi hKratHi hKmaxHi
  -- (2) `egloRange1NonResErr ≤ 1752 * D₀ * n ^ (-0.075 * η) * egloRScale n m`
  have h1NRBd : egloRange1NonResErr n m D₀ R_2 B3c ≤
      (1752 * (D₀ : ℝ)) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m := by
    rw [hScaleEq]; unfold egloRange1NonResErr
    have hD0Ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
    have hA : 288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L_m : ℝ) * (R_2 : ℝ) ≤
        576 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
      have hR : (R_2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (L_m : ℝ) := by
        have h1 : (n : ℝ) ^ (1 - (0.50 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3) := by
          rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
        have h2 := mul_le_mul_of_nonneg_left hLmLo (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
        linarith [show 2 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - η / 3)) =
          (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (1 - η / 3) by ring]
      have hLogMul : (L_m : ℝ) ≤ Real.log (n : ℝ) * (L_m : ℝ) := by nlinarith
      have hR2' : (R_2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * (L_m : ℝ)) :=
        le_trans hR (mul_le_mul_of_nonneg_left hLogMul (by positivity))
      have hM' := mul_le_mul_of_nonneg_left hR2' (by positivity : (0 : ℝ) ≤ 288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L_m : ℝ))
      linarith only [hM', show 288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L_m : ℝ) * (2 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (Real.log (n : ℝ) * (L_m : ℝ))) =
                  576 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
    have hB : 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ≤
        1152 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
      have h1 : (1 : ℝ) ≤ 4 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((L_m : ℝ) ^ 2) := by
        have hLm2Lo : (1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * (η / 3)) ≤ (L_m : ℝ) ^ 2 := by
          have hP : (n : ℝ) ^ (1 - η / 3) * (n : ℝ) ^ (1 - η / 3) = (n : ℝ) ^ (2 - 2 * (η / 3)) := by
            rw [← Real.rpow_add hnPosR]; congr 1; ring
          nlinarith [mul_le_mul hLmLo hLmLo (by positivity) (by positivity)]
        have hG1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * (η / 3)) := by
          rw [← Real.rpow_add hnPosR]; exact le_trans (by norm_num) (le_trans hPow64 (hRpowMono (by linarith)))
        have hM' := mul_le_mul_of_nonneg_left hLm2Lo (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
        linarith only [hG1, hM', show 4 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * (η / 3))) =
          (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) ^ (2 - 2 * (η / 3)) by ring]
      have hProd := mul_le_mul h1 h1Log (by positivity) (by positivity)
      have hM' := mul_le_mul_of_nonneg_left hProd (by positivity : (0 : ℝ) ≤ 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2))
      linarith only [hM', show 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 * (1 + Real.log (n : ℝ))) =
                  144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) by ring,
                show 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (4 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((L_m : ℝ) ^ 2) * (2 * Real.log (n : ℝ))) =
                  1152 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
    have hC : 24 * (B3c : ℝ) * (n : ℝ) * (R_2 : ℝ) ≤
        24 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
      have hRn : (R_2 : ℝ) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) := by
        have h1 : (n : ℝ) ^ (1 - (0.50 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) := by
          conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
        linarith
      have hLog1 : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      have h1 : (B3c : ℝ) * (R_2 : ℝ) ≤ ((L_m : ℝ) ^ 2) * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * ((n : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul hB3cLe (le_trans hRn (mul_le_mul_of_nonneg_left hLog1 (by positivity))) (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 24 * (n : ℝ))
      have h3 : 24 * (n : ℝ) * (((L_m : ℝ) ^ 2) * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * ((n : ℝ) * Real.log (n : ℝ)))) ≤
          24 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by
        have hEq : 24 * (n : ℝ) * (((L_m : ℝ) ^ 2) * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * ((n : ℝ) * Real.log (n : ℝ)))) =
            24 * (1 : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) := by ring
        rw [hEq]; nlinarith [show 0 ≤ 24 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by positivity]
      linarith [show 24 * (n : ℝ) * ((B3c : ℝ) * (R_2 : ℝ)) = 24 * (B3c : ℝ) * (n : ℝ) * (R_2 : ℝ) by ring]
    linarith [show (1752 * (D₀ : ℝ)) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) =
                576 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) +
                1152 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) +
                24 * (D₀ : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  -- (3) `egloNearDiskErr ≤ 864 * n ^ (-0.05 * η) * egloRScale n m`
  have hNearBd : egloNearDiskErr n m R_disk B3c ≤
      864 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m := by
    rw [hScaleEq]; unfold egloNearDiskErr
    have hMinLe : ((min n (R_disk + 4 * L_m) : ℕ) : ℝ) ≤ 9 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) := by
      have h1 : ((min n (R_disk + 4 * L_m) : ℕ) : ℝ) ≤ (R_disk : ℝ) + 4 * (L_m : ℝ) := by
        have : min n (R_disk + 4 * L_m) ≤ R_disk + 4 * L_m := min_le_right _ _
        exact_mod_cast this
      have h2 : (n : ℝ) ^ (1 - (0.085 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
      have h3 : (n : ℝ) ^ (1 - η / 3) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnPosR]; exact hRpowMono (by linarith)
      linarith
    have hProd := mul_le_mul (mul_le_mul hB3cLe hMinLe (Nat.cast_nonneg _) (by positivity)) h1Log (by positivity) (by positivity)
    have hM' := mul_le_mul_of_nonneg_left hProd (by positivity : (0 : ℝ) ≤ 48 * (n : ℝ))
    linarith [show 48 * (n : ℝ) * ((B3c : ℝ) * ((min n (R_disk + 4 * L_m) : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) =
                48 * (B3c : ℝ) * (n : ℝ) * ((min n (R_disk + 4 * L_m) : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) by ring,
              show 48 * (n : ℝ) * (((L_m : ℝ) ^ 2) * (9 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (n : ℝ)) * (2 * Real.log (n : ℝ))) =
                864 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  -- (4) Shared `egloAnnulusErr R_cut ≤ 4896 * n ^ (-0.05 * η) * egloRScale n m` for any `R_cut ≥ (n ^ η) / 2`!
  have hAnnBd : ∀ R_cut : ℕ, (n : ℝ) ^ η / 2 ≤ (R_cut : ℝ) →
      egloAnnulusErr n m R_disk R_cut B3c ≤ 4896 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m := fun R_cut hRcLo => by
    rw [hScaleEq]; unfold egloAnnulusErr
    set δ : ℕ := (4 * L_m * R_cut) / R_disk
    set R_lo : ℕ := max 1 (R_cut - δ)
    set R_hi : ℕ := min n (R_cut + δ)
    have hδLe : (δ : ℝ) ≤ 16 * (n : ℝ) ^ (-(0.24 : ℝ) * η) * (R_cut : ℝ) := by
      have h1 : (δ : ℝ) ≤ (4 * (L_m : ℝ) * (R_cut : ℝ)) / (R_disk : ℝ) := by
        dsimp only [δ]
        have := Nat.cast_div_le (α := ℝ) (m := 4 * L_m * R_cut) (n := R_disk)
        push_cast at this; exact this
      have h2 : (4 * (L_m : ℝ) * (R_cut : ℝ)) / (R_disk : ℝ) ≤
          (4 * (2 * (n : ℝ) ^ (1 - η / 3)) * (R_cut : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.085 : ℝ) * η)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLmHi (by norm_num)) (Nat.cast_nonneg _))
          (by positivity) hRDLo
      have h3 : (4 * (2 * (n : ℝ) ^ (1 - η / 3)) * (R_cut : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - (0.085 : ℝ) * η)) =
          16 * (n : ℝ) ^ ((0.085 : ℝ) * η - η / 3) * (R_cut : ℝ) := by
        have hDiv : (n : ℝ) ^ (1 - η / 3) / (n : ℝ) ^ (1 - (0.085 : ℝ) * η) = (n : ℝ) ^ ((0.085 : ℝ) * η - η / 3) := by
          rw [← Real.rpow_sub hnPosR]; congr 1; ring
        rw [← hDiv]; ring
      have h4 : (n : ℝ) ^ ((0.085 : ℝ) * η - η / 3) ≤ (n : ℝ) ^ (-(0.24 : ℝ) * η) := hRpowMono (by linarith)
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 16)) (Nat.cast_nonneg R_cut)
      linarith
    have hδHalf : 2 * (δ : ℝ) ≤ (R_cut : ℝ) := by
      have h32 : 32 * (n : ℝ) ^ (-(0.24 : ℝ) * η) ≤ 1 := by
        rw [show -(0.24 : ℝ) * η = -((0.24 : ℝ) * η) by ring, Real.rpow_neg hnPosR.le,
            mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPosR _)]
        linarith
      have hM' := mul_le_mul_of_nonneg_right h32 (Nat.cast_nonneg R_cut : (0 : ℝ) ≤ (R_cut : ℝ))
      linarith
    have hδLeNat : δ ≤ R_cut := by
      have : (δ : ℝ) ≤ (R_cut : ℝ) := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ (δ : ℝ))]
      exact_mod_cast this
    have hRloGe : (R_cut : ℝ) / 2 ≤ (R_lo : ℝ) := by
      have h1 : (R_cut - δ : ℕ) ≤ R_lo := le_max_right 1 _
      have h2 : ((R_cut - δ : ℕ) : ℝ) = (R_cut : ℝ) - (δ : ℝ) := Nat.cast_sub hδLeNat
      have h3 : ((R_cut - δ : ℕ) : ℝ) ≤ (R_lo : ℝ) := by exact_mod_cast h1
      linarith
    have hRcPos : (0 : ℝ) < (R_cut : ℝ) := by linarith [Real.rpow_pos_of_pos hnPosR η]
    have hCardLe : ((Finset.Icc R_lo R_hi).card : ℝ) ≤ 2 * (δ : ℝ) + 1 := by
      have h1 : (Finset.Icc R_lo R_hi).card ≤ 2 * δ + 1 := by
        rw [Nat.card_Icc]
        have hLoGe : R_cut - δ ≤ R_lo := le_max_right 1 _
        have hHiLe : R_hi ≤ R_cut + δ := min_le_right _ _
        omega
      exact_mod_cast h1
    have hFrac : ((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ) ≤ 68 * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
      have h1 : ((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ) ≤ (2 * (δ : ℝ) + 1) / ((R_cut : ℝ) / 2) :=
        div_le_div₀ (by positivity) hCardLe (by positivity) hRloGe
      have h2 : (2 * (δ : ℝ) + 1) / ((R_cut : ℝ) / 2) = 4 * ((δ : ℝ) / (R_cut : ℝ)) + 2 / (R_cut : ℝ) := by
        field_simp [hRcPos.ne']; ring
      have h3 : (δ : ℝ) / (R_cut : ℝ) ≤ 16 * (n : ℝ) ^ (-(0.24 : ℝ) * η) :=
        (div_le_iff₀ hRcPos).mpr hδLe
      have h4 : 2 / (R_cut : ℝ) ≤ 4 * (n : ℝ) ^ (-η) := by
        have h4a : 2 / (R_cut : ℝ) ≤ 2 / ((n : ℝ) ^ η / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hRcLo
        rw [Real.rpow_neg hnPosR.le]; field_simp [(Real.rpow_pos_of_pos hnPosR η).ne'] at h4a ⊢; linarith
      have h5 : (n : ℝ) ^ (-(0.24 : ℝ) * η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
      have h6 : (n : ℝ) ^ (-η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
      linarith
    have hLog1 : (B3c : ℝ) ≤ Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) := by nlinarith [sq_nonneg (L_m : ℝ)]
    have hProd := mul_le_mul hLog1 hFrac (by positivity) (by positivity)
    have hM' := mul_le_mul_of_nonneg_left hProd (by positivity : (0 : ℝ) ≤ 72 * ((n : ℝ) ^ 2))
    linarith [show 72 * ((n : ℝ) ^ 2) * ((B3c : ℝ) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ))) =
                72 * (B3c : ℝ) * ((n : ℝ) ^ 2) * (((Finset.Icc R_lo R_hi).card : ℝ) / (R_lo : ℝ)) by ring,
              show 72 * ((n : ℝ) ^ 2) * (Real.log (n : ℝ) * ((L_m : ℝ) ^ 2) * (68 * (n : ℝ) ^ (-(0.075 : ℝ) * η))) =
                4896 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((L_m : ℝ) ^ 2)) by ring]
  have hAnnRB2 := hAnnBd (RB2 n) hRB.1
  have hAnnR2 := hAnnBd R_2 (le_trans hRB.1 (by exact_mod_cast hRB2R2))
  -- (5) `egloCollarStripErr ≤ (4 + 2 D) * 6792 * n ^ (-0.075 * η) * egloRScale n m`
  have hColBd : egloCollarStripErr n p.R0 (RB2 n) m R_disk B3c ≤
      ((4 + 2 * (D : ℝ)) * 6792) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m :=
    egloCollarStripErr_rpow_le hnPosR hnGe1R hEtaPos hLogGe1 hPow64 hRB.1 hLmHi hKratHi hB3cLe
  -- Combine ALL error bounds!
  have hCombined : egloMobiusErr n p.R0 (RB2 n) m R_disk D_cut D₀ +
      2 * (egloRange1NonResErr n m D₀ R_2 B3c +
           egloNearDiskErr n m R_disk B3c +
           egloAnnulusErr n m R_disk (RB2 n) B3c +
           egloAnnulusErr n m R_disk R_2 B3c +
           egloCollarStripErr n p.R0 (RB2 n) m R_disk B3c) ≤ (n : ℝ) ^ (-(0.065 : ℝ) * η) * egloRScale n m := by
    have hE : egloRange1NonResErr n m D₀ R_2 B3c +
        egloNearDiskErr n m R_disk B3c +
        egloAnnulusErr n m R_disk (RB2 n) B3c +
        egloAnnulusErr n m R_disk R_2 B3c +
        egloCollarStripErr n p.R0 (RB2 n) m R_disk B3c ≤
        C_err * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m := by
      have hXY : 0 ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m :=
        mul_nonneg (Real.rpow_nonneg hnPosR.le _) hScalePos.le
      have hId : (1752 * (D₀ : ℝ) + 10680 + (4 + 2 * (D : ℝ)) * 6792) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m =
          (1752 * (D₀ : ℝ)) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m +
          864 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m +
          4896 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m +
          4896 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m +
          ((4 + 2 * (D : ℝ)) * 6792) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m +
          24 * ((n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m) := by ring
      dsimp only [C_err]
      linarith only [h1NRBd, hNearBd, hAnnRB2, hAnnR2, hColBd, hXY, hId]
    have hLeCall : (C_mob + 2 * C_err) * (n : ℝ) ^ (-(0.075 : ℝ) * η) ≤ C_all * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnPosR.le _)
      dsimp only [C_all]; linarith only [le_max_left (C_mob + 2 * C_err) C_t3]
    have hFinal := mul_le_mul_of_nonneg_right (le_trans hLeCall hPowEps) hScalePos.le
    have hDist : (C_mob + 2 * C_err) * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m =
        C_mob * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m +
        2 * (C_err * (n : ℝ) ^ (-(0.075 : ℝ) * η) * egloRScale n m) := by ring
    linarith only [hMobBd, hE, hFinal, hDist]
  have hMobMono : egloMobiusErr n p.R0 (RB2 n) m R_disk D_cut 1 ≤
      egloMobiusErr n p.R0 (RB2 n) m R_disk D_cut D₀ := by
    unfold egloMobiusErr
    have hD0Ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
    have hD0Sq : (1 : ℝ) ^ 2 ≤ (D₀ : ℝ) ^ 2 := by nlinarith only [hD0Ge1]
    have hC2 : (0 : ℝ) ≤ 2 * ((2 + 10 * (Fintype.card (PaperBand1DirIdx p.R0) + 2) : ℕ) : ℝ) := by positivity
    have h1 : (1 : ℝ) * ((n / RB2 n : ℕ) : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) ≤
        (D₀ : ℝ) * ((n / RB2 n : ℕ) : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) := by
      have hNN : 0 ≤ ((n / RB2 n : ℕ) : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hLogPos])
      nlinarith only [hD0Ge1, hNN]
    have h2 : ((1 : ℝ) ^ 2) * (((n / RB2 n : ℕ) : ℝ) ^ 2) * (D_cut : ℝ) ≤
        ((D₀ : ℝ) ^ 2) * (((n / RB2 n : ℕ) : ℝ) ^ 2) * (D_cut : ℝ) := by
      have hNN : 0 ≤ (((n / RB2 n : ℕ) : ℝ) ^ 2) * (D_cut : ℝ) :=
        mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      nlinarith only [hD0Sq, hNN]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (n : ℝ))
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC2
    · simpa only [Nat.cast_one] using h1
    · simpa only [Nat.cast_one] using h2
  have h1LogNN : 0 ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogPos]
  have hErrNN1 : 0 ≤ egloRange1NonResErr n m D₀ R_2 B3c := by unfold egloRange1NonResErr; positivity
  have hErrNN2 : 0 ≤ egloAnnulusErr n m R_disk R_2 B3c := by unfold egloAnnulusErr; positivity
  have hErrNN3 : 0 ≤ egloNearDiskErr n m R_disk B3c := by unfold egloNearDiskErr; positivity
  have hErrNN4 : 0 ≤ egloAnnulusErr n m R_disk (RB2 n) B3c := by unfold egloAnnulusErr; positivity
  have hErrNN5 : 0 ≤ egloCollarStripErr n p.R0 (RB2 n) m R_disk B3c := by unfold egloCollarStripErr; positivity
  -- Assemble all 7 conclusions!
  dsimp only [δ_pow]
  refine ⟨?_, ?_, fun a isIm => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact le_trans (egloT2_L1_osc_le hn2 hM hRB2Pos hRB2n hm hmn hRD1 hRDn hDc1 hDcn c₁ c₂ B₃)
      (by linarith only [hCombined, hMobMono, hErrNN1, hErrNN2])
  · exact le_trans (egloT1_L1_osc_le hn2 hM hRB2Pos hRB2n hm hmn hRD1 hRDn hDc1 hDcn c₁ c₂ B₃)
      (by linarith only [hCombined, hMobMono, hErrNN1, hErrNN2])
  · exact le_trans (egloT2Hat_L1_osc_le hn2 hM hRB2Pos hRB2R2 hR2n hD₀ hm hmn hRD1 hRDn hDc1 hDcn a isIm c₁ c₂ B₃) hCombined
  · exact le_trans (egloT1Hat_L1_osc_le hn2 hM hRB2Pos hRB2R2 hR2n hD₀ hm hmn hRD1 hRDn hDc1 hDcn a isIm c₁ c₂ B₃) hCombined
  · exact le_trans (egloT2Sin_L1_le hn2 hM hRB2Pos hRB2R2 hR2n hD₀ hm hmn hRD1 hRDn hDc1 hDcn a c₁ c₂ B₃)
      (by linarith only [hCombined, hErrNN1, hErrNN2, hErrNN3, hErrNN4, hErrNN5])
  · exact le_trans (egloT1Sin_L1_le hn2 hM hRB2Pos hRB2R2 hR2n hD₀ hm hmn hRD1 hRDn hDc1 hDcn a c₁ c₂ B₃)
      (by linarith only [hCombined, hErrNN1, hErrNN2, hErrNN3, hErrNN4, hErrNN5])
  · intro v hv
    have hT3 := egloT3_pointwise_osc_le hn2 hM hRB2Pos hm hmn c₁ c₂ B₃ hv
    have hSqrtLo : (n : ℝ) ^ (η / 6) ≤ Real.sqrt (m : ℝ) := by
      have hSq : ((n : ℝ) ^ (η / 6)) ^ 2 ≤ (m : ℝ) := by
        have hP : ((n : ℝ) ^ (η / 6)) ^ 2 = (n : ℝ) ^ (η / 3) := by
          rw [sq, ← Real.rpow_add hnPosR]; congr 1; ring
        linarith
      have := Real.sqrt_le_sqrt hSq
      rwa [Real.sqrt_sq (Real.rpow_nonneg hnPosR.le _)] at this
    have hInvSqrt : 1 / Real.sqrt (m : ℝ) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
      have h1 : 1 / Real.sqrt (m : ℝ) ≤ 1 / (n : ℝ) ^ (η / 6) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnPosR _) hSqrtLo
      have h2 : 1 / (n : ℝ) ^ (η / 6) = (n : ℝ) ^ (-(η / 6)) := by
        rw [Real.rpow_neg hnPosR.le, one_div]
      have h3 : (n : ℝ) ^ (-(η / 6)) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
      linarith
    have hInvRB : 1 / (RB2 n : ℝ) ≤ 2 * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
      have h1 : 1 / (RB2 n : ℝ) ≤ 1 / ((n : ℝ) ^ η / 2) :=
        one_div_le_one_div_of_le (by positivity) hRB.1
      have h2 : 1 / ((n : ℝ) ^ η / 2) = 2 * (n : ℝ) ^ (-η) := by
        rw [Real.rpow_neg hnPosR.le]; field_simp [(Real.rpow_pos_of_pos hnPosR η).ne']
      have h3 : (n : ℝ) ^ (-η) ≤ (n : ℝ) ^ (-(0.075 : ℝ) * η) := hRpowMono (by linarith)
      linarith
    have hA : 540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / Real.sqrt (m : ℝ) ≤
        1080 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
      have h1 := mul_le_mul h1Log hInvSqrt (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 540 * ((n : ℝ) ^ 2))
      linarith [show 540 * ((n : ℝ) ^ 2) * ((1 + Real.log (n : ℝ)) * (1 / Real.sqrt (m : ℝ))) =
                  540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / Real.sqrt (m : ℝ) by ring,
                show 540 * ((n : ℝ) ^ 2) * (2 * Real.log (n : ℝ) * (n : ℝ) ^ (-(0.075 : ℝ) * η)) =
                  1080 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) by ring]
    have hB : 36 * ((n : ℝ) ^ 2) / (RB2 n : ℝ) ≤
        72 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hInvRB (by positivity : (0 : ℝ) ≤ 36 * ((n : ℝ) ^ 2))
      have h2 : ((n : ℝ) ^ 2) ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by nlinarith [sq_nonneg (n : ℝ)]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 72 * (n : ℝ) ^ (-(0.075 : ℝ) * η))
      linarith [show 36 * ((n : ℝ) ^ 2) * (1 / (RB2 n : ℝ)) = 36 * ((n : ℝ) ^ 2) / (RB2 n : ℝ) by ring,
                show 36 * ((n : ℝ) ^ 2) * (2 * (n : ℝ) ^ (-(0.075 : ℝ) * η)) =
                  72 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * ((n : ℝ) ^ 2) by ring]
    have hLeCall : C_t3 * (n : ℝ) ^ (-(0.075 : ℝ) * η) ≤ C_all * (n : ℝ) ^ (-(0.075 : ℝ) * η) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnPosR.le _)
      dsimp only [C_all]; linarith [le_max_right (C_mob + 2 * C_err) C_t3]
    have hFinal := mul_le_mul_of_nonneg_right (le_trans hLeCall hPowEps) (by positivity : 0 ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ))
    have hMul := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity : (0 : ℝ) ≤ 8 + 4 * (D : ℝ))
    have hEqC : (8 + 4 * (D : ℝ)) * (1080 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) +
        72 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ))) =
        C_t3 * (n : ℝ) ^ (-(0.075 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by dsimp only [C_t3]; ring
    linarith [hT3, hMul, hEqC, hFinal,
      show (n : ℝ) ^ (-(0.065 : ℝ) * η) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) =
        (n : ℝ) ^ (-(0.065 : ℝ) * η) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) by ring]

/-- **MASTER ASYMPTOTIC OSCILLATION THEOREM (`exists_N_eglo_rs_osc_small`)**:
    Arbitrary-`ε > 0` corollary of `exists_N_eglo_rs_osc_rpow`. -/
theorem exists_N_eglo_rs_osc_small (p : ScheduleBase) (hEtaPos : 0 < p.eta1) (hEtaLe : p.eta1 ≤ 1 / 4)
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hD₀ : 0 < D₀)
    (RB2 : ℕ → ℕ) (N_rb : ℕ)
    (hRB2Band : ∀ n ≥ N_rb, (n : ℝ) ^ p.eta1 / 2 ≤ (RB2 n : ℝ) ∧ (RB2 n : ℝ) ≤ (n : ℝ) ^ p.eta1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N_osc : ℕ, ∀ n ≥ N_osc, ∀ (hn : 0 < n),
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      ∀ (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 m),
        (∑ ij : Fin m × Fin m,
          ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} : ℝ)) -
             egloT2 hn p.R0 M_dir (RB2 n) hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ ε * egloRScale n m ∧
        (∑ ij : Fin m × Fin m,
          ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs (RB2 n) v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) -
             egloT1 hn p.R0 M_dir (RB2 n) hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ ε * egloRScale n m ∧
        (∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
          (∑ ij : Fin m × Fin m,
            ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
               egloT2Hat hn p.R0 M_dir (RB2 n) D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ ε * egloRScale n m ∧
          (∑ ij : Fin m × Fin m,
            ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a (RB2 n) v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
               egloT1Hat hn p.R0 M_dir (RB2 n) D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ ε * egloRScale n m ∧
          (∑ w ∈ paperRefinedCellPts hn p.R0 M_dir c₂,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false|) ≤
            ε * egloRScale n m ∧
          (∑ q ∈ paperRefinedCellPts hn p.R0 M_dir c₁,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a (RB2 n) v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true|) ≤
            ε * egloRScale n m) ∧
        (∀ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
          |(band3CollinearPairs (RB2 n) v (paperRefinedCellPts hn p.R0 M_dir c₁)
              (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) -
            egloT3 hn p.R0 M_dir (RB2 n) hm c₁ c₂ B₃| ≤
            ε * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
  obtain ⟨N0, hN0⟩ := exists_N_eglo_rs_osc_rpow p hEtaPos hEtaLe hM hD₀ RB2 N_rb hRB2Band
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_ge (show (0 : ℝ) < (0.065 : ℝ) * p.eta1 by positivity) (1 / ε)
  refine ⟨max (max N0 N1) 1, fun n hnGe hn c₁ c₂ B₃ => ?_⟩
  have hBase := hN0 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe) hn c₁ c₂ B₃
  have hnPosR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPowLe : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) ≤ ε := by
    have h1 : 1 / ε ≤ (n : ℝ) ^ ((0.065 : ℝ) * p.eta1) :=
      hN1 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe)
    have hPowPos : 0 < (n : ℝ) ^ ((0.065 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPosR _
    rw [div_le_iff₀ hε] at h1
    rw [show -(0.065 : ℝ) * p.eta1 = -((0.065 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPosR.le]
    exact (inv_le_iff_one_le_mul₀ hPowPos).mpr (by linarith)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hScaleNN : 0 ≤ egloRScale n (egloMicroGridM p n) := by unfold egloRScale egloScaleB; positivity
  have hM1 : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * egloRScale n (egloMicroGridM p n) ≤
      ε * egloRScale n (egloMicroGridM p n) := mul_le_mul_of_nonneg_right hPowLe hScaleNN
  have hM2 : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤
      ε * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hPowLe (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ))
    linarith [show (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) =
                (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) by ring,
              show ε * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) = ε * ((n : ℝ) ^ 2) * Real.log (n : ℝ) by ring]
  refine ⟨le_trans hBase.1 hM1, le_trans hBase.2.1 hM1, fun a isIm => ?_, fun v hv => le_trans (hBase.2.2.2 v hv) hM2⟩
  have hCh := hBase.2.2.1 a isIm
  exact ⟨le_trans hCh.1 hM1, le_trans hCh.2.1 hM1, le_trans hCh.2.2.1 hM1, le_trans hCh.2.2.2 hM1⟩

/-- Pointwise single-site upper bound on Band-3 collinear pairs with fixed second endpoint `w`:
    for every `v, w ∈ Fin n × Fin n` and `C₁`, `band3CollinearPairs RB2 v C₁ {w} ≤ 2 * (n / RB2) + 1`
    whenever `0 < n` and `1 ≤ RB2`. Needed for the one-step jump bound of `ruleGloOscWeight`. -/
lemma band3CollinearPairs_singleton_le {n RB2 : ℕ} (hn : 0 < n) (hRB2 : 1 ≤ RB2)
    (v w : Fin n × Fin n) (C₁ : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v C₁ {w} ≤ 2 * (n / RB2) + 1 := by
  rw [band3CollinearPairs_symm]
  have hMono : band3CollinearPairs RB2 v {w} C₁ ≤ band3CollinearPairs RB2 v {w} Finset.univ := by
    unfold band3CollinearPairs
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.product_subset_product_right (Finset.subset_univ _)))
  have hBd := band3CollinearPairs_subset_univ_le hn hRB2 v {w}
  simp only [Finset.card_singleton, one_mul] at hBd
  exact le_trans hMono hBd

/-- Symmetric single-site upper bound on Band-3 collinear pairs with fixed first endpoint `q`. -/
lemma band3CollinearPairs_singleton_left_le {n RB2 : ℕ} (hn : 0 < n) (hRB2 : 1 ≤ RB2)
    (v q : Fin n × Fin n) (C₂ : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v {q} C₂ ≤ 2 * (n / RB2) + 1 := by
  rw [band3CollinearPairs_symm]
  exact band3CollinearPairs_singleton_le hn hRB2 v q C₂

end NoThreeInLine.Closure
