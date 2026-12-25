import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloOsc2Final

/-!
# Concrete `I_glo` Good-Cell Coordinate-2 Macro Oscillation & `exists_Mdir_osc2_bound` (`ConcreteGloOsc2Good`)

Completes the good-interior-cell chord/Möbius approximation (`osc2_goodMicroSq_approx`),
the exact `2 * N₂`-cancellation cell sum (`osc2_goodCell_sum_le`), the full 6-region
assembly (`osc2_total_geom_sum_le`), and the final asymptotic theorem `exists_Mdir_osc2_bound`
discharging `osc2_macro_err` of `egloBand3_signed_drift_decomp_clean` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators ArithmeticFunction.Moebius
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Exact Lattice Rectangle Characterization of `microSquarePts` & Möbius Constant Bound -/

/-- Exact lattice rectangle `[u₀, u₀ + L₁) × [v₀, v₀ + L₂)` characterization of `microSquarePts hn hm i j`
    with `n / m ≤ L₁, L₂ ≤ n / m + 1`, `u₀ + L₁ ≤ n`, `v₀ + L₂ ≤ n`, and `card = L₁ * L₂`! -/
lemma microSquarePts_eq_rect {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i j : Fin m) :
    let u₀ : ℕ := (i.1 * n + m - 1) / m
    let u₁ : ℕ := ((i.1 + 1) * n + m - 1) / m
    let v₀ : ℕ := (j.1 * n + m - 1) / m
    let v₁ : ℕ := ((j.1 + 1) * n + m - 1) / m
    let L₁ : ℕ := u₁ - u₀
    let L₂ : ℕ := v₁ - v₀
    u₀ + L₁ ≤ n ∧ v₀ + L₂ ≤ n ∧
    n / m ≤ L₁ ∧ L₁ ≤ n / m + 1 ∧ n / m ≤ L₂ ∧ L₂ ≤ n / m + 1 ∧
    microSquarePts hn hm i j = (Finset.univ.filter fun w : Fin n × Fin n =>
      u₀ ≤ w.1.1 ∧ w.1.1 < u₀ + L₁ ∧ v₀ ≤ w.2.1 ∧ w.2.1 < v₀ + L₂) ∧
    (microSquarePts hn hm i j).card = L₁ * L₂ := by
  intro u₀ u₁ v₀ v₁ L₁ L₂
  have hCeilIff : ∀ (k x : ℕ), k * n ≤ m * x ↔ (k * n + m - 1) / m ≤ x := fun k x => by
    constructor
    · intro h
      have hLt : k * n + m - 1 < (x + 1) * m := by
        have h1 : k * n + m ≤ (x + 1) * m := by rw [add_mul, one_mul, mul_comm x m]; omega
        omega
      have := (Nat.div_lt_iff_lt_mul hm).mpr hLt; omega
    · intro h
      by_contra hLt; push Not at hLt
      have hGe : (x + 1) * m ≤ k * n + m - 1 := by
        have h1 : m * x + 1 ≤ k * n := hLt
        rw [add_mul, one_mul, mul_comm x m]; omega
      have := (Nat.le_div_iff_mul_le hm).mpr hGe; omega
  have hBounds1D : ∀ a : Fin m,
      let a₀ := (a.1 * n + m - 1) / m
      let a₁ := ((a.1 + 1) * n + m - 1) / m
      a₀ ≤ a₁ ∧ a₁ ≤ n ∧ n / m ≤ a₁ - a₀ ∧ a₁ - a₀ ≤ n / m + 1 := fun a => by
    intro a₀ a₁
    have hLe : a₀ ≤ a₁ := Nat.div_le_div_right (by
      have : a.1 * n ≤ (a.1 + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ a.1)
      omega)
    have hLeN : a₁ ≤ n := by
      have h1 : (a.1 + 1) * n + m - 1 < (n + 1) * m := by
        have ha : (a.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n a.2
        have h2 : (n + 1) * m = m * n + m := by ring
        omega
      have := (Nat.div_lt_iff_lt_mul hm).mpr h1; omega
    have hLo : a₀ + n / m ≤ a₁ := by
      have h1 : a₀ * m ≤ a.1 * n + m - 1 := Nat.div_mul_le_self _ _
      have h2 : (n / m) * m ≤ n := Nat.div_mul_le_self _ _
      have h3 : (a₀ + n / m) * m ≤ (a.1 + 1) * n + m - 1 := by
        have h4 : (a₀ + n / m) * m = a₀ * m + (n / m) * m := add_mul _ _ _
        have h5 : (a.1 + 1) * n = a.1 * n + n := by ring
        omega
      exact (Nat.le_div_iff_mul_le hm).mpr h3
    have hHi : a₁ ≤ a₀ + n / m + 1 := by
      have h1 : a.1 * n + m - 1 < (a₀ + 1) * m := by
        have hdm : m * a₀ + (a.1 * n + m - 1) % m = a.1 * n + m - 1 := Nat.div_add_mod _ m
        have hml := Nat.mod_lt (a.1 * n + m - 1) hm
        have heq : (a₀ + 1) * m = m * a₀ + m := by ring
        omega
      have h2 : n < (n / m + 1) * m := by
        have hdm := Nat.div_add_mod n m
        have hml := Nat.mod_lt n hm
        have heq : (n / m + 1) * m = m * (n / m) + m := by ring
        omega
      have h3 : (a.1 + 1) * n + m - 1 < (a₀ + n / m + 2) * m := by
        have h5 : (a.1 + 1) * n = a.1 * n + n := by ring
        have h6 : (a₀ + n / m + 2) * m = (a₀ + 1) * m + (n / m + 1) * m := by ring
        omega
      have := (Nat.div_lt_iff_lt_mul hm).mpr h3; omega
    exact ⟨hLe, hLeN, by omega, by omega⟩
  have hBi := hBounds1D i
  have hBj := hBounds1D j
  have huEq : u₀ + L₁ = u₁ := Nat.add_sub_of_le hBi.1
  have hvEq : v₀ + L₂ = v₁ := Nat.add_sub_of_le hBj.1
  have hCoordIff : ∀ (a : Fin m) (x : Fin n),
      (m * x.1) / n = a.1 ↔
        (a.1 * n + m - 1) / m ≤ x.1 ∧ x.1 < ((a.1 + 1) * n + m - 1) / m := fun a x => by
    have h1 : (m * x.1) / n = a.1 ↔ a.1 * n ≤ m * x.1 ∧ m * x.1 < (a.1 + 1) * n := by
      constructor
      · intro hq
        have hd := Nat.div_add_mod (m * x.1) n; have hr := Nat.mod_lt (m * x.1) hn
        have hmul : (a.1 + 1) * n = a.1 * n + n := by ring
        rw [hq, mul_comm n a.1] at hd; constructor <;> omega
      · rintro ⟨hlo, hhi⟩
        have hGe : a.1 ≤ (m * x.1) / n := (Nat.le_div_iff_mul_le hn).mpr hlo
        have hLt : (m * x.1) / n < a.1 + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hhi
        omega
    rw [h1, hCeilIff a.1 x.1]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨hlo, ?_⟩
      by_contra hGe; push Not at hGe
      have := (hCeilIff (a.1 + 1) x.1).mpr hGe; omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨hlo, ?_⟩
      by_contra hGe; push Not at hGe
      have := (hCeilIff (a.1 + 1) x.1).mp hGe; omega
  have hSetEq : microSquarePts hn hm i j = (Finset.univ.filter fun w : Fin n × Fin n =>
      u₀ ≤ w.1.1 ∧ w.1.1 < u₀ + L₁ ∧ v₀ ≤ w.2.1 ∧ w.2.1 < v₀ + L₂) := by
    ext w
    simp only [microSquarePts, microSquareOfPt, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, Fin.ext_iff, huEq, hvEq]
    rw [hCoordIff i w.1, hCoordIff j w.2, and_assoc]
  have hCard : (microSquarePts hn hm i j).card = L₁ * L₂ := by
    have hIco1 : (Finset.Ico u₀ (u₀ + L₁)).card = L₁ := by rw [Nat.card_Ico]; omega
    have hIco2 : (Finset.Ico v₀ (v₀ + L₂)).card = L₂ := by rw [Nat.card_Ico]; omega
    calc (microSquarePts hn hm i j).card
        = (Finset.Ico u₀ (u₀ + L₁) ×ˢ Finset.Ico v₀ (v₀ + L₂)).card := by
          rw [hSetEq]
          refine Finset.card_bij (fun w _ => (w.1.1, w.2.1)) ?_ ?_ ?_
          · intro w hw
            have h := (Finset.mem_filter.mp hw).2
            exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h.1, h.2.1⟩, Finset.mem_Ico.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
          · intro w₁ _ w₂ _ hEq
            exact Prod.ext (Fin.ext (congrArg Prod.fst hEq)) (Fin.ext (congrArg Prod.snd hEq))
          · intro xy hxy
            rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
            rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
            rcases Finset.mem_Ico.mp hy with ⟨hy1, hy2⟩
            exact ⟨(⟨xy.1, by omega⟩, ⟨xy.2, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2, hy1, hy2⟩, rfl⟩
      _ = L₁ * L₂ := by rw [Finset.card_product, hIco1, hIco2]
  exact ⟨by omega, by omega, hBi.2.2.1, hBi.2.2.2, hBj.2.2.1, hBj.2.2.2, hSetEq, hCard⟩

/-- Elementary bound `|∑ k ∈ Icc 1 K, μ(k) / k²| ≤ 2` for every `K : ℕ`. -/
lemma abs_sum_moebius_div_sq_le_two (K : ℕ) :
    |∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / ((k : ℝ) ^ 2)| ≤ 2 := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hEach : ∀ k ∈ Finset.Icc 1 K, |(μ k : ℝ) / ((k : ℝ) ^ 2)| ≤ (1 : ℝ) / ((k : ℝ) ^ 2) := fun k _ => by
    rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) (sq_nonneg (k : ℝ))
  refine le_trans (Finset.sum_le_sum hEach) ?_
  have hTele : ∀ M : ℕ, (∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 - 1 / ((max 1 M : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 0), Finset.sum_empty]
      simp
    | succ m ih =>
      by_cases hm : m < 1
      · have hEmp : Finset.Icc 2 (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hEmp, Finset.sum_empty, max_eq_left (by omega : m + 1 ≤ 1)]; simp
      · have h1m : 1 ≤ m := by omega
        have hIns : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hNot : m + 1 ∉ Finset.Icc 2 m := by simp only [Finset.mem_Icc]; omega
        rw [hIns, Finset.sum_insert hNot, max_eq_right (by omega : 1 ≤ m + 1)]
        rw [max_eq_right h1m] at ih
        have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h1m
        have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hStep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hEq : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hmPos.ne', hm1Pos.ne']; ring
          rw [hEq]
          refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hmPos hm1Pos) ?_
          push_cast; nlinarith
        linarith
  by_cases hK0 : K = 0
  · subst hK0; simp [Finset.Icc_eq_empty]
  · have hIns : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNot : 1 ∉ Finset.Icc 2 K := by simp only [Finset.mem_Icc]; omega
    rw [hIns, Finset.sum_insert hNot]
    have hMaxPos : (0 : ℝ) < ((max 1 K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hInvPos : (0 : ℝ) < 1 / ((max 1 K : ℕ) : ℝ) := div_pos one_pos hMaxPos
    linarith [hTele K]

/-! ### 2. Good-Cell Predicate & Interior Micro-Square Chord-Möbius Approximation -/

/-- Good macro-cell predicate relative to anchor `v₀ ∈ B₃` and radii `(R_disk, R_strip)`:
    `c₂` is nonempty and every `w ∈ paperRefinedCellPts c₂` avoids both the `R_disk`-disk
    and all 4 `R_strip`-angular strips around `v₀`. -/
def isGoodOsc2Cell {n R0 : ℕ} (hn : 0 < n) (M_dir R_disk R_strip : ℕ) (v₀ : Fin n × Fin n)
    (c₂ : PaperRefinedCell R0) : Prop :=
  (paperRefinedCellPts hn R0 M_dir c₂).Nonempty ∧
  ∀ w ∈ paperRefinedCellPts hn R0 M_dir c₂,
    R_disk < rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ∧
    R_strip < ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ∧
    R_strip < ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ∧
    2 * R_strip < (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ∧
    2 * R_strip < (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs

/-- Any point `w` in a bad cell (`¬ isGoodOsc2Cell c₂`) lies in the `(2 R_disk, 2 R_strip)` bad region
    around `v₀`, provided `n / M_dir ≤ R_strip` and `R_strip ≤ R_disk`! -/
lemma mem_badRegion_of_not_isGoodOsc2Cell {n R0 M_dir R_disk R_strip : ℕ}
    (hn : 0 < n) (hR0 : 1 ≤ R0) (hM : 0 < M_dir)
    (hDiam : n / M_dir ≤ R_strip) (hSD : R_strip ≤ R_disk)
    (v₀ : Fin n × Fin n) (c₂ : PaperRefinedCell R0)
    (hNot : ¬ isGoodOsc2Cell hn M_dir R_disk R_strip v₀ c₂)
    {w : Fin n × Fin n} (hw : w ∈ paperRefinedCellPts hn R0 M_dir c₂) :
    rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ 2 * R_disk ∨
    ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ 2 * R_strip ∨
    ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ 2 * R_strip ∨
    (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 4 * R_strip ∨
    (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 4 * R_strip := by
  have hNe : (paperRefinedCellPts hn R0 M_dir c₂).Nonempty := ⟨w, hw⟩
  have hEx : ∃ w₁ ∈ paperRefinedCellPts hn R0 M_dir c₂,
      ¬ (R_disk < rInfVec ((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ), (w₁.2.1 : ℤ) - (v₀.2.1 : ℤ)) ∧
         R_strip < ((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ∧
         R_strip < ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ∧
         2 * R_strip < (((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ∧
         2 * R_strip < (((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs) := by
    by_contra hAll; push Not at hAll; exact hNot ⟨hNe, hAll⟩
  rcases hEx with ⟨w₁, hw₁, hFail⟩
  have hDiff := paperRefinedCellPts_coord_diff_le hn hR0 hM c₂ hw hw₁
  have hxD : ((w.1.1 : ℤ) - (w₁.1.1 : ℤ)).natAbs ≤ R_strip := le_trans hDiff.1 hDiam
  have hyD : ((w.2.1 : ℤ) - (w₁.2.1 : ℤ)).natAbs ≤ R_strip := le_trans hDiff.2 hDiam
  by_cases h1 : rInfVec ((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ), (w₁.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ R_disk
  · left; unfold rInfVec at h1 ⊢; omega
  by_cases h2 : ((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ R_strip
  · right; left; omega
  by_cases h3 : ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ R_strip
  · right; right; left; omega
  by_cases h4 : (((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 2 * R_strip
  · right; right; right; left; omega
  by_cases h5 : (((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 2 * R_strip
  · right; right; right; right; omega
  exact absurd ⟨by omega, by omega, by omega, by omega, by omega⟩ hFail

private lemma osc2_slope_lip_helper {n M_dir R_disk R_strip : ℕ}
    (hnPos : (0 : ℝ) < (n : ℝ)) (hRdiskPos : (0 : ℝ) < (R_disk : ℝ))
    (hRstripPos : (0 : ℝ) < (R_strip : ℝ))
    (a b a₀ b₀ : ℤ)
    (hda : (a - a₀).natAbs ≤ n / M_dir) (hdb : (b - b₀).natAbs ≤ n / M_dir)
    (hb : R_strip / 2 < b.natAbs) (hb0 : R_strip / 2 < b₀.natAbs)
    (hba : b.natAbs ≤ a.natAbs) (hba0 : b₀.natAbs ≤ a₀.natAbs)
    (han : a.natAbs < n) (ha0n : a₀.natAbs < n)
    (haGe : (R_disk : ℝ) / 2 ≤ (a.natAbs : ℝ))
    (hsa : 0 < a * a₀) (hsb : 0 < b * b₀) :
    let τ_eff : ℝ := (R_strip : ℝ) / (2 * (n : ℝ))
    τ_eff ≤ |(b : ℝ) / (a : ℝ)| ∧ τ_eff ≤ |(b₀ : ℝ) / (a₀ : ℝ)| ∧
    0 < ((b : ℝ) / (a : ℝ)) * ((b₀ : ℝ) / (a₀ : ℝ)) ∧
    |(b : ℝ) / (a : ℝ) - (b₀ : ℝ) / (a₀ : ℝ)| ≤ 4 * ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ) := by
  intro τ_eff
  have hAbsEq : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ (z : ℝ))]
      have h1 : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.natAbs_of_nonneg h
      simpa using h1.symm
    · rw [abs_of_nonpos (by exact_mod_cast h : (z : ℝ) ≤ 0)]
      have h1 : ((z.natAbs : ℤ) : ℝ) = -(z : ℝ) := by exact_mod_cast Int.ofNat_natAbs_of_nonpos h
      simpa using h1.symm
  have haPos : (0 : ℝ) < |(a : ℝ)| := by rw [hAbsEq]; exact lt_of_lt_of_le (by positivity) haGe
  have ha0Pos : (0 : ℝ) < |(a₀ : ℝ)| := by rw [hAbsEq]; exact Nat.cast_pos.mpr (by omega)
  have haNe : (a : ℝ) ≠ 0 := abs_pos.mp haPos
  have ha0Ne : (a₀ : ℝ) ≠ 0 := abs_pos.mp ha0Pos
  have hbGeR : (R_strip : ℝ) / 2 ≤ |(b : ℝ)| := by
    rw [hAbsEq]; have hNat : R_strip ≤ 2 * b.natAbs := by omega
    have hR : (R_strip : ℝ) ≤ 2 * (b.natAbs : ℝ) := by exact_mod_cast hNat
    linarith
  have hb0GeR : (R_strip : ℝ) / 2 ≤ |(b₀ : ℝ)| := by
    rw [hAbsEq]; have hNat : R_strip ≤ 2 * b₀.natAbs := by omega
    have hR : (R_strip : ℝ) ≤ 2 * (b₀.natAbs : ℝ) := by exact_mod_cast hNat
    linarith
  have haLeN : |(a : ℝ)| ≤ (n : ℝ) := by rw [hAbsEq]; exact_mod_cast han.le
  have ha0LeN : |(a₀ : ℝ)| ≤ (n : ℝ) := by rw [hAbsEq]; exact_mod_cast ha0n.le
  have hτ1 : τ_eff ≤ |(b : ℝ) / (a : ℝ)| := by
    rw [abs_div]; dsimp only [τ_eff]
    calc (R_strip : ℝ) / (2 * (n : ℝ)) = ((R_strip : ℝ) / 2) / (n : ℝ) := by ring
      _ ≤ |(b : ℝ)| / |(a : ℝ)| := div_le_div₀ (abs_nonneg (b : ℝ)) hbGeR haPos haLeN
  have hτ2 : τ_eff ≤ |(b₀ : ℝ) / (a₀ : ℝ)| := by
    rw [abs_div]; dsimp only [τ_eff]
    calc (R_strip : ℝ) / (2 * (n : ℝ)) = ((R_strip : ℝ) / 2) / (n : ℝ) := by ring
      _ ≤ |(b₀ : ℝ)| / |(a₀ : ℝ)| := div_le_div₀ (abs_nonneg (b₀ : ℝ)) hb0GeR ha0Pos ha0LeN
  have hSame : 0 < ((b : ℝ) / (a : ℝ)) * ((b₀ : ℝ) / (a₀ : ℝ)) := by
    have h1 : (0 : ℝ) < (a : ℝ) * (a₀ : ℝ) := by exact_mod_cast hsa
    have h2 : (0 : ℝ) < (b : ℝ) * (b₀ : ℝ) := by exact_mod_cast hsb
    rw [show ((b : ℝ) / (a : ℝ)) * ((b₀ : ℝ) / (a₀ : ℝ)) = ((b : ℝ) * (b₀ : ℝ)) / ((a : ℝ) * (a₀ : ℝ)) by ring]
    exact div_pos h2 h1
  have hDiffS : |(b : ℝ) / (a : ℝ) - (b₀ : ℝ) / (a₀ : ℝ)| ≤ 4 * ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ) := by
    have hEq : (b : ℝ) / (a : ℝ) - (b₀ : ℝ) / (a₀ : ℝ) =
        (((b : ℝ) - (b₀ : ℝ)) * (a₀ : ℝ) - (b₀ : ℝ) * ((a : ℝ) - (a₀ : ℝ))) / ((a : ℝ) * (a₀ : ℝ)) := by
      field_simp [haNe, ha0Ne]; ring
    rw [hEq, abs_div, abs_mul]
    have hdbR : |(b : ℝ) - (b₀ : ℝ)| ≤ ((n / M_dir : ℕ) : ℝ) := by
      have hEqZ : ((b : ℝ) - (b₀ : ℝ)) = ((b - b₀ : ℤ) : ℝ) := by push_cast; ring
      rw [hEqZ, hAbsEq]; exact_mod_cast hdb
    have hdaR : |(a : ℝ) - (a₀ : ℝ)| ≤ ((n / M_dir : ℕ) : ℝ) := by
      have hEqZ : ((a : ℝ) - (a₀ : ℝ)) = ((a - a₀ : ℤ) : ℝ) := by push_cast; ring
      rw [hEqZ, hAbsEq]; exact_mod_cast hda
    have hb0LeA0 : |(b₀ : ℝ)| ≤ |(a₀ : ℝ)| := by rw [hAbsEq, hAbsEq]; exact_mod_cast hba0
    have hNum : |((b : ℝ) - (b₀ : ℝ)) * (a₀ : ℝ) - (b₀ : ℝ) * ((a : ℝ) - (a₀ : ℝ))| ≤
        2 * ((n / M_dir : ℕ) : ℝ) * |(a₀ : ℝ)| := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right hdbR (abs_nonneg (a₀ : ℝ))
      have h2 := mul_le_mul hb0LeA0 hdaR (abs_nonneg _) (abs_nonneg (a₀ : ℝ))
      linarith
    calc |((b : ℝ) - (b₀ : ℝ)) * (a₀ : ℝ) - (b₀ : ℝ) * ((a : ℝ) - (a₀ : ℝ))| / (|(a : ℝ)| * |(a₀ : ℝ)|)
        ≤ (2 * ((n / M_dir : ℕ) : ℝ) * |(a₀ : ℝ)|) / (|(a : ℝ)| * |(a₀ : ℝ)|) :=
          div_le_div_of_nonneg_right hNum (mul_pos haPos ha0Pos).le
      _ = 2 * ((n / M_dir : ℕ) : ℝ) / |(a : ℝ)| := by field_simp [haPos.ne', ha0Pos.ne']
      _ ≤ 2 * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by rwa [hAbsEq])
      _ = 4 * ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ) := by ring
  exact ⟨hτ1, hτ2, hSame, hDiffS⟩

set_option maxHeartbeats 1600000 in
/-- **GOOD INTERIOR MICRO-SQUARE CHORD-MÖBIUS APPROXIMATION (`osc2_goodMicroSq_approx`)**:
    On any good refined cell `c₂` (with anchor `w₀ ∈ c₂`), for ANY `v ∈ B₃` (within `n / m` of `v₀`),
    ANY `K₁ : FixedMacroKey`, and ANY interior micro-square `B₂ = microSquarePts ij ⊆ c₂`:
    there exists a **`ij`-INDEPENDENT** real value `M_ref` (`|M_ref| ≤ 4 * (n / R_disk) * (1 + ln n)`)
    such that the average `(1 / |B₂|) * ∑ w ∈ B₂, band3CollinearPairs RB2 v (fixedMacroCellPts K₁) {w}`
    matches `M_ref` within `E_good_pt`! -/
theorem osc2_goodMicroSq_approx {n m R0 M_dir RB2 K R_disk R_strip : ℕ}
    (hn2 : 2 ≤ n) (hR0 : 1 ≤ R0) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (hm : 0 < m) (h2m : 2 * m ≤ n) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hRstrip : 1 ≤ R_strip) (hDiam : 4 * (n / M_dir + n / m + 1) ≤ R_strip)
    (hSep : 4 * R_strip + 2 * (n / m) + 2 ≤ R_disk)
    (hDiskRB : 4 * (RB2 + 1) ≤ R_disk)
    (v₀ v : Fin n × Fin n)
    (hvClose : rInfVec ((v.1.1 : ℤ) - (v₀.1.1 : ℤ), (v.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ n / m)
    (K₁ : FixedMacroKey) (c₂ : PaperRefinedCell R0)
    (hGood : isGoodOsc2Cell (by omega : 0 < n) M_dir R_disk R_strip v₀ c₂) :
    let hn : 0 < n := by omega
    let E_mob : ℝ :=
      (((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)) * (1 + Real.log (n : ℝ)) +
      (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) +
      (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
      ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2)
    let δ_C : ℝ :=
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2))) +
      4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2)
    let E_good_pt : ℝ :=
      5 + δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) +
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))
    ∃ M_ref : ℝ,
      |M_ref| ≤ (4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)) ∧
      ∀ ij : Fin m × Fin m,
        microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂ →
        |(1 / ((microSquarePts hn hm ij.1 ij.2).card : ℝ)) *
          (∑ w ∈ microSquarePts hn hm ij.1 ij.2,
            (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ)) - M_ref| ≤ E_good_pt := by
  intro hn E_mob δ_C E_good_pt
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hRdiskPos : (0 : ℝ) < (R_disk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRstripPos : (0 : ℝ) < (R_strip : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNmPos : 1 ≤ n / m := by
    have : 1 * m ≤ n := by omega
    exact (Nat.le_div_iff_mul_le hm).mpr this
  have hNmPosR : (0 : ℝ) < ((n / m : ℕ) : ℝ) := Nat.cast_pos.mpr hNmPos
  have hEmobNN : 0 ≤ E_mob := by positivity
  have hDeltaCNN : 0 ≤ δ_C := by positivity
  have hEgoodNN : 0 ≤ E_good_pt := by positivity
  -- Case split on whether `fixedMacroCellPts hn K₁` is empty!
  by_cases hK1Emp : ¬ (fixedMacroCellPts hn K₁).Nonempty
  · refine ⟨0, by rw [abs_zero]; positivity, fun ij _ => ?_⟩
    have hEmp : fixedMacroCellPts hn K₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK1Emp
    have hZero : ∀ w : Fin n × Fin n, band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} = 0 := fun w => by
      unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp
    simp [hZero, hEgoodNN]
  push Not at hK1Emp
  rcases hK1Emp with ⟨p₀, hp₀⟩
  -- Extract exact rectangle `[x₁, x₂) × [y₁, y₂) ⊆ [0, 1)²` for `fixedMacroPoly K₁`!
  have hRectEx : ∃ x₁ x₂ y₁ y₂ : ℝ,
      fixedMacroPoly K₁ = Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂ ∧
      0 ≤ x₁ ∧ x₂ ≤ 1 ∧ 0 ≤ y₁ ∧ y₂ ≤ 1 :=
    ⟨_, _, _, _, fixedMacroPoly_eq_rectangle K₁, fixedMacroPoly_rect_bounds K₁⟩
  rcases hRectEx with ⟨x₁, x₂, y₁, y₂, hPolyEq, hx₁0, hx₂1, hy₁0, hy₂1⟩
  have hCellRect : fixedMacroCellPts hn K₁ = latticeCellPts n (Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂) := by
    unfold fixedMacroCellPts; rw [hPolyEq]
  have hp0Mem : ((p₀.1.1 : ℝ) / (n : ℝ), (p₀.2.1 : ℝ) / (n : ℝ)) ∈ Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂ := by
    rw [hCellRect] at hp₀
    simp only [latticeCellPts, Finset.mem_filter, Finset.mem_univ, true_and] at hp₀
    exact hp₀
  have hx₁1 : x₁ ≤ 1 := le_trans hp0Mem.1.1 (le_trans hp0Mem.1.2.le hx₂1)
  have hx₂0 : 0 ≤ x₂ := le_trans hx₁0 (le_trans hp0Mem.1.1 hp0Mem.1.2.le)
  have hy₁1 : y₁ ≤ 1 := le_trans hp0Mem.2.1 (le_trans hp0Mem.2.2.le hy₂1)
  have hy₂0 : 0 ≤ y₂ := le_trans hy₁0 (le_trans hp0Mem.2.1 hp0Mem.2.2.le)
  have hxv0 : 0 ≤ (v.1.1 : ℝ) / (n : ℝ) := by positivity
  have hxv1 : (v.1.1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnPos).mpr (by exact_mod_cast v.1.2.le)
  have hyv0 : 0 ≤ (v.2.1 : ℝ) / (n : ℝ) := by positivity
  have hyv1 : (v.2.1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnPos).mpr (by exact_mod_cast v.2.2.le)
  -- Pick anchor `w₀ ∈ c₂`!
  let w₀ : Fin n × Fin n := hGood.1.choose
  have hw₀ : w₀ ∈ paperRefinedCellPts hn R0 M_dir c₂ := hGood.1.choose_spec
  let dOf : Fin n × Fin n → ℤ × ℤ := fun w => ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
  let d₀ : ℤ × ℤ := dOf w₀
  -- Establish uniform separation, sign constancy, and sector constancy across ALL `w ∈ c₂`!
  have hWProps : ∀ w ∈ paperRefinedCellPts hn R0 M_dir c₂,
      R_disk / 2 ≤ rInfVec (dOf w) ∧
      R_strip / 2 < (dOf w).1.natAbs ∧ R_strip / 2 < (dOf w).2.natAbs ∧
      ((dOf w).1 - d₀.1).natAbs ≤ n / M_dir ∧ ((dOf w).2 - d₀.2).natAbs ≤ n / M_dir ∧
      (0 < (dOf w).1 * d₀.1) ∧ (0 < (dOf w).2 * d₀.2) ∧
      ((dOf w).2.natAbs ≤ (dOf w).1.natAbs ↔ d₀.2.natAbs ≤ d₀.1.natAbs) := by
    intro w hw
    have hg := hGood.2 w hw
    have hDiff := paperRefinedCellPts_coord_diff_le hn hR0 hM c₂ hw hw₀
    have hvx : ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_left _ _) hvClose
    have hvy : ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_right _ _) hvClose
    have hRinfGe : R_disk / 2 ≤ rInfVec (dOf w) := by
      have h1 := hg.1; unfold rInfVec at h1 ⊢; dsimp only [dOf]; omega
    have hDxGe : R_strip / 2 < (dOf w).1.natAbs := by have := hg.2.1; dsimp only [dOf]; omega
    have hDyGe : R_strip / 2 < (dOf w).2.natAbs := by have := hg.2.2.1; dsimp only [dOf]; omega
    have hD1 : ((dOf w).1 - d₀.1).natAbs ≤ n / M_dir := by
      have hEq : (dOf w).1 - d₀.1 = (w.1.1 : ℤ) - (w₀.1.1 : ℤ) := by dsimp only [dOf, d₀]; ring
      rw [hEq]; exact hDiff.1
    have hD2 : ((dOf w).2 - d₀.2).natAbs ≤ n / M_dir := by
      have hEq : (dOf w).2 - d₀.2 = (w.2.1 : ℤ) - (w₀.2.1 : ℤ) := by dsimp only [dOf, d₀]; ring
      rw [hEq]; exact hDiff.2
    have hSameSign : ∀ a b : ℤ, R_strip / 2 < a.natAbs → (a - b).natAbs ≤ n / M_dir → 0 < a * b := fun a b ha hab => by
      rcases le_total 0 a with h | h
      · have : 0 < a := by omega
        have : 0 < b := by omega
        nlinarith
      · have : a < 0 := by omega
        have : b < 0 := by omega
        nlinarith
    have hSign1 : 0 < (dOf w).1 * d₀.1 := hSameSign _ _ hDxGe hD1
    have hSign2 : 0 < (dOf w).2 * d₀.2 := hSameSign _ _ hDyGe hD2
    have hDiag : R_strip < ((dOf w).1.natAbs : ℤ) - ((dOf w).2.natAbs : ℤ) ∨
        R_strip < ((dOf w).2.natAbs : ℤ) - ((dOf w).1.natAbs : ℤ) := by
      have h4 := hg.2.2.2.1; have h5 := hg.2.2.2.2
      set dx : ℤ := (w.1.1 : ℤ) - (v.1.1 : ℤ)
      set dy : ℤ := (w.2.1 : ℤ) - (v.2.1 : ℤ)
      set dx0 : ℤ := (w.1.1 : ℤ) - (v₀.1.1 : ℤ)
      set dy0 : ℤ := (w.2.1 : ℤ) - (v₀.2.1 : ℤ)
      have hdxDiff : (dx - dx0).natAbs ≤ n / m := by
        have : dx - dx0 = -((v.1.1 : ℤ) - (v₀.1.1 : ℤ)) := by dsimp only [dx, dx0]; ring
        rw [this, Int.natAbs_neg]; exact hvx
      have hdyDiff : (dy - dy0).natAbs ≤ n / m := by
        have : dy - dy0 = -((v.2.1 : ℤ) - (v₀.2.1 : ℤ)) := by dsimp only [dy, dy0]; ring
        rw [this, Int.natAbs_neg]; exact hvy
      have hSubGt : (R_strip : ℤ) < (dx - dy).natAbs := by omega
      have hAddGt : (R_strip : ℤ) < (dx + dy).natAbs := by omega
      change R_strip < (dx.natAbs : ℤ) - (dy.natAbs : ℤ) ∨ R_strip < (dy.natAbs : ℤ) - (dx.natAbs : ℤ)
      omega
    have hSec : (dOf w).2.natAbs ≤ (dOf w).1.natAbs ↔ d₀.2.natAbs ≤ d₀.1.natAbs := by
      have hAbs1 : (((dOf w).1.natAbs : ℤ) - (d₀.1.natAbs : ℤ)).natAbs ≤ n / M_dir := by omega
      have hAbs2 : (((dOf w).2.natAbs : ℤ) - (d₀.2.natAbs : ℤ)).natAbs ≤ n / M_dir := by omega
      rcases hDiag with h | h <;> constructor <;> intro _ <;> omega
    exact ⟨hRinfGe, hDxGe, hDyGe, hD1, hD2, hSign1, hSign2, hSec⟩
  -- Define anchor constants `chord₀`, `C₀`, `G_lo`, `G_hi`, `H_lo`, `H_hi`, `M_K`, `M_ref`!
  let isH : Prop := d₀.2.natAbs ≤ d₀.1.natAbs
  let chordOf : ℤ × ℤ → ℝ := fun d =>
    if isH then rectChordLenH x₁ x₂ y₁ y₂ ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ((d.2 : ℝ) / (d.1 : ℝ))
    else rectChordLenV x₁ x₂ y₁ y₂ ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ((d.1 : ℝ) / (d.2 : ℝ))
  let COf : ℤ × ℤ → ℝ := fun d => ((n : ℝ) / (rInfVec d : ℝ)) * chordOf d
  let C₀ : ℝ := COf d₀
  have hChord01 : ∀ d : ℤ × ℤ, 0 ≤ chordOf d ∧ chordOf d ≤ 1 := fun d => by
    dsimp only [chordOf]; split_ifs
    · exact ⟨rectChordLenH_nonneg _ _ _ _ _ _ _, rectChordLenH_le_one hx₁0 hx₂1⟩
    · exact ⟨rectChordLenH_nonneg _ _ _ _ _ _ _, rectChordLenH_le_one hy₁0 hy₂1⟩
  have hD0Props := hWProps w₀ hw₀
  have hRinf0Ge : R_disk / 2 ≤ rInfVec d₀ := hD0Props.1
  have hRinf0GeR : (R_disk : ℝ) / 2 ≤ (rInfVec d₀ : ℝ) := by
    have h1 : (R_disk : ℕ) ≤ 2 * rInfVec d₀ + 1 := by omega
    -- Actually `R_disk < rInfVec (w₀ - v₀)` and `rInfVec(v - v₀) ≤ n/m`, so `R_disk - n/m ≤ rInfVec d₀` and `2*(n/m) < R_disk`!
    have h2 : R_disk ≤ 2 * rInfVec d₀ := by
      have hg := (hGood.2 w₀ hw₀).1; unfold rInfVec at hg ⊢; dsimp only [d₀, dOf]
      have hvx : ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_left _ _) hvClose
      have hvy : ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_right _ _) hvClose
      omega
    have h2R : (R_disk : ℝ) ≤ 2 * (rInfVec d₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hRinf0Pos : (0 : ℝ) < (rInfVec d₀ : ℝ) := lt_of_lt_of_le (by positivity) hRinf0GeR
  have hC0NN : 0 ≤ C₀ := mul_nonneg (div_nonneg hnPos.le hRinf0Pos.le) (hChord01 d₀).1
  have hC0Le : C₀ ≤ 2 * (n : ℝ) / (R_disk : ℝ) := by
    dsimp only [C₀, COf]
    calc ((n : ℝ) / (rInfVec d₀ : ℝ)) * chordOf d₀
        ≤ ((n : ℝ) / (rInfVec d₀ : ℝ)) * 1 := mul_le_mul_of_nonneg_left (hChord01 d₀).2 (by positivity)
      _ = (n : ℝ) / (rInfVec d₀ : ℝ) := mul_one _
      _ ≤ (n : ℝ) / ((R_disk : ℝ) / 2) := div_le_div_of_nonneg_left hnPos.le (by positivity) hRinf0GeR
      _ = 2 * (n : ℝ) / (R_disk : ℝ) := by ring
  -- Cutoff integers `G_lo ≤ G_hi ≤ n`:
  set G_lo : ℕ := (rInfVec d₀ - n / M_dir) / (RB2 + 1)
  set G_hi : ℕ := (rInfVec d₀ + n / M_dir) / (RB2 + 1)
  have hRinf0LtN : rInfVec d₀ < n := by
    unfold rInfVec; dsimp only [d₀, dOf]; have := w₀.1.2; have := w₀.2.2; have := v.1.2; have := v.2.2; omega
  have hGloGe1 : 1 ≤ G_lo := by
    have hNum : RB2 + 1 ≤ rInfVec d₀ - n / M_dir := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < RB2 + 1)).mpr (by omega)
  have hGloLeGhi : G_lo ≤ G_hi := Nat.div_le_div_right (by omega)
  have hGhiLeBound : (G_hi : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) := by
    have hMul : G_hi * (RB2 + 1) ≤ rInfVec d₀ + n / M_dir := Nat.div_mul_le_self _ _
    have hNM : n / M_dir ≤ n := Nat.div_le_self n M_dir
    have hLe : G_hi * RB2 ≤ 2 * n := by
      have h1 : G_hi * RB2 ≤ G_hi * (RB2 + 1) := Nat.mul_le_mul_left G_hi (Nat.le_succ RB2)
      omega
    have hLeR : (G_hi : ℝ) * (RB2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hLe
    exact (le_div_iff₀ (Nat.cast_pos.mpr hRB2)).mpr hLeR
  have hGhiLeN : G_hi ≤ n := by
    have hMul : G_hi * (RB2 + 1) ≤ rInfVec d₀ + n / M_dir := Nat.div_mul_le_self _ _
    have hNM : n / M_dir ≤ n := Nat.div_le_self n M_dir
    have h2 : 2 * G_hi ≤ G_hi * (RB2 + 1) := by
      rw [mul_comm 2 G_hi]; exact Nat.mul_le_mul_left G_hi (by omega)
    omega
  have hGloLeN : G_lo ≤ n := le_trans hGloLeGhi hGhiLeN
  set H_lo : ℝ := ∑ g ∈ Finset.Icc 1 G_lo, (1 : ℝ) / (g : ℝ)
  set H_hi : ℝ := ∑ g ∈ Finset.Icc 1 G_hi, (1 : ℝ) / (g : ℝ)
  set M_K : ℝ := ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / ((k : ℝ) ^ 2)
  let M_ref : ℝ := C₀ * (H_lo * M_K)
  have hMKAbs : |M_K| ≤ 2 := abs_sum_moebius_div_sq_le_two K
  have hHarmBound : ∀ G : ℕ, 1 ≤ G → G ≤ n → (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    intro G hG1 hGn
    have hLog := Real.log_le_log (Nat.cast_pos.mpr hG1) (by exact_mod_cast hGn : (G : ℝ) ≤ (n : ℝ))
    have hHB := (harmonic_sum_bounds hG1).2
    linarith only [hLog, hHB]
  have hHloNN : 0 ≤ H_lo := Finset.sum_nonneg fun _ _ => by positivity
  have hHloLe : H_lo ≤ 1 + Real.log (n : ℝ) := hHarmBound G_lo hGloGe1 hGloLeN
  have hHhiLe : H_hi ≤ 1 + Real.log (n : ℝ) := hHarmBound G_hi (le_trans hGloGe1 hGloLeGhi) hGhiLeN
  have hMrefAbs : |M_ref| ≤ (4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)) := by
    dsimp only [M_ref]
    rw [abs_mul, abs_of_nonneg hC0NN, abs_mul, abs_of_nonneg hHloNN]
    calc C₀ * (H_lo * |M_K|)
        ≤ (2 * (n : ℝ) / (R_disk : ℝ)) * ((1 + Real.log (n : ℝ)) * 2) :=
          mul_le_mul hC0Le (mul_le_mul hHloLe hMKAbs (abs_nonneg _) (by linarith only [hLogNN])) (by positivity) (by positivity)
      _ = (4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)) := by ring
  -- Bound `H_hi - H_lo ≤ (8 * (n / M_dir) + 4 * (RB2 + 1)) / R_disk`!
  have hHdiff : H_hi - H_lo ≤ (8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ) := by
    have hSplit : Finset.Icc 1 G_hi = Finset.Icc 1 G_lo ∪ Finset.Icc (G_lo + 1) G_hi := by
      ext g; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hDisj : Disjoint (Finset.Icc 1 G_lo) (Finset.Icc (G_lo + 1) G_hi) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    have hEqSub : H_hi - H_lo = ∑ g ∈ Finset.Icc (G_lo + 1) G_hi, (1 : ℝ) / (g : ℝ) := by
      dsimp only [H_hi, H_lo]; rw [hSplit, Finset.sum_union hDisj]; ring
    rw [hEqSub]
    have hGloPos : (0 : ℝ) < (G_lo : ℝ) := Nat.cast_pos.mpr hGloGe1
    have hEach : ∀ g ∈ Finset.Icc (G_lo + 1) G_hi, (1 : ℝ) / (g : ℝ) ≤ 1 / (G_lo : ℝ) := fun g hg =>
      div_le_div_of_nonneg_left zero_le_one hGloPos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hg).1; omega : G_lo ≤ g))
    have hSumLe : (∑ g ∈ Finset.Icc (G_lo + 1) G_hi, (1 : ℝ) / (g : ℝ)) ≤ ((G_hi - G_lo : ℕ) : ℝ) / (G_lo : ℝ) := by
      calc ∑ g ∈ Finset.Icc (G_lo + 1) G_hi, (1 : ℝ) / (g : ℝ)
          ≤ ∑ _g ∈ Finset.Icc (G_lo + 1) G_hi, (1 / (G_lo : ℝ)) := Finset.sum_le_sum hEach
        _ = ((Finset.Icc (G_lo + 1) G_hi).card : ℝ) * (1 / (G_lo : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((G_hi - G_lo : ℕ) : ℝ) / (G_lo : ℝ) := by
            rw [Nat.card_Icc, show G_hi + 1 - (G_lo + 1) = G_hi - G_lo by omega]; ring
    have hGloUp : rInfVec d₀ - n / M_dir < (G_lo + 1) * (RB2 + 1) := by
      have hdm : (RB2 + 1) * G_lo + (rInfVec d₀ - n / M_dir) % (RB2 + 1) = rInfVec d₀ - n / M_dir :=
        Nat.div_add_mod _ (RB2 + 1)
      have hml := Nat.mod_lt (rInfVec d₀ - n / M_dir) (by omega : 0 < RB2 + 1)
      have heq : (G_lo + 1) * (RB2 + 1) = (RB2 + 1) * G_lo + (RB2 + 1) := by ring
      omega
    have hNumLe : ((G_hi - G_lo : ℕ) : ℝ) * ((RB2 + 1 : ℕ) : ℝ) ≤ 2 * ((n / M_dir : ℕ) : ℝ) + ((RB2 + 1 : ℕ) : ℝ) := by
      have h1 : G_hi * (RB2 + 1) ≤ rInfVec d₀ + n / M_dir := Nat.div_mul_le_self _ _
      have hNat : (G_hi - G_lo) * (RB2 + 1) ≤ 2 * (n / M_dir) + (RB2 + 1) := by
        have hSub : (G_hi - G_lo) * (RB2 + 1) + G_lo * (RB2 + 1) = G_hi * (RB2 + 1) := by
          rw [← add_mul, Nat.sub_add_cancel hGloLeGhi]
        have hStep : (G_lo + 1) * (RB2 + 1) = G_lo * (RB2 + 1) + (RB2 + 1) := by ring
        omega
      exact_mod_cast hNat
    have hDenGe : (R_disk : ℝ) / 4 ≤ (G_lo : ℝ) * ((RB2 + 1 : ℕ) : ℝ) := by
      have hBig : R_disk ≤ 4 * (G_lo * (RB2 + 1)) := by
        have hg := (hGood.2 w₀ hw₀).1
        have hvx : ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_left _ _) hvClose
        have hvy : ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_right _ _) hvClose
        have hD0 : R_disk ≤ rInfVec d₀ + n / m := by unfold rInfVec at hg ⊢; dsimp only [d₀, dOf]; omega
        have hStep : (G_lo + 1) * (RB2 + 1) = G_lo * (RB2 + 1) + (RB2 + 1) := by ring
        omega
      have hBigR : (R_disk : ℝ) ≤ 4 * ((G_lo : ℝ) * ((RB2 + 1 : ℕ) : ℝ)) := by exact_mod_cast hBig
      linarith only [hBigR]
    have hRBPos : (0 : ℝ) < ((RB2 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ∑ g ∈ Finset.Icc (G_lo + 1) G_hi, (1 : ℝ) / (g : ℝ)
        ≤ ((G_hi - G_lo : ℕ) : ℝ) / (G_lo : ℝ) := hSumLe
      _ = (((G_hi - G_lo : ℕ) : ℝ) * ((RB2 + 1 : ℕ) : ℝ)) / ((G_lo : ℝ) * ((RB2 + 1 : ℕ) : ℝ)) := by
          field_simp [hGloPos.ne', hRBPos.ne']
      _ ≤ (2 * ((n / M_dir : ℕ) : ℝ) + ((RB2 + 1 : ℕ) : ℝ)) / ((R_disk : ℝ) / 4) :=
          div_le_div₀ (by positivity) hNumLe (by positivity) hDenGe
      _ = (8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ) := by ring
  -- Pointwise coefficient bound `|COf (dOf w) - C₀| ≤ δ_C` for EVERY `w ∈ c₂`!
  have hCDiff : ∀ w ∈ paperRefinedCellPts hn R0 M_dir c₂, |COf (dOf w) - C₀| ≤ δ_C := by
    intro w hw
    have hP := hWProps w hw
    have hRwGe : (R_disk : ℝ) / 2 ≤ (rInfVec (dOf w) : ℝ) := by
      have hg := (hGood.2 w hw).1
      have hvx : ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_left _ _) hvClose
      have hvy : ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ n / m := le_trans (le_max_right _ _) hvClose
      have h2 : R_disk ≤ 2 * rInfVec (dOf w) := by unfold rInfVec at hg ⊢; dsimp only [dOf]; omega
      have h2R : (R_disk : ℝ) ≤ 2 * (rInfVec (dOf w) : ℝ) := by exact_mod_cast h2
      linarith only [h2R]
    have hRwPos : (0 : ℝ) < (rInfVec (dOf w) : ℝ) := lt_of_lt_of_le (by positivity) hRwGe
    have hRinfDiff : |(rInfVec (dOf w) : ℝ) - (rInfVec d₀ : ℝ)| ≤ ((n / M_dir : ℕ) : ℝ) := by
      have hNat : ((rInfVec (dOf w) : ℤ) - (rInfVec d₀ : ℤ)).natAbs ≤ n / M_dir := by
        unfold rInfVec; omega
      have hZ : -(((n / M_dir : ℕ) : ℤ)) ≤ (rInfVec (dOf w) : ℤ) - (rInfVec d₀ : ℤ) ∧
          (rInfVec (dOf w) : ℤ) - (rInfVec d₀ : ℤ) ≤ ((n / M_dir : ℕ) : ℤ) := by omega
      have h1 : -(((n / M_dir : ℕ) : ℝ)) ≤ (rInfVec (dOf w) : ℝ) - (rInfVec d₀ : ℝ) := by
        have h := (Int.cast_le (R := ℝ)).mpr hZ.1; push_cast at h; exact h
      have h2 : (rInfVec (dOf w) : ℝ) - (rInfVec d₀ : ℝ) ≤ ((n / M_dir : ℕ) : ℝ) := by
        have h := (Int.cast_le (R := ℝ)).mpr hZ.2; push_cast at h; exact h
      exact abs_le.mpr ⟨h1, h2⟩
    have hInvDiff : |(n : ℝ) / (rInfVec (dOf w) : ℝ) - (n : ℝ) / (rInfVec d₀ : ℝ)| ≤
        4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2) := by
      have hEq : (n : ℝ) / (rInfVec (dOf w) : ℝ) - (n : ℝ) / (rInfVec d₀ : ℝ) =
          -(n : ℝ) * ((rInfVec (dOf w) : ℝ) - (rInfVec d₀ : ℝ)) / ((rInfVec (dOf w) : ℝ) * (rInfVec d₀ : ℝ)) := by
        field_simp [hRwPos.ne', hRinf0Pos.ne']; ring
      rw [hEq, abs_div, abs_mul, abs_neg, abs_of_pos hnPos, abs_of_pos (mul_pos hRwPos hRinf0Pos)]
      have hDenGe : ((R_disk : ℝ) ^ 2) / 4 ≤ (rInfVec (dOf w) : ℝ) * (rInfVec d₀ : ℝ) := by
        have hM := mul_le_mul hRwGe hRinf0GeR (by positivity) hRwPos.le
        linarith only [hM, show ((R_disk : ℝ) / 2) * ((R_disk : ℝ) / 2) = ((R_disk : ℝ) ^ 2) / 4 by ring]
      calc (n : ℝ) * |(rInfVec (dOf w) : ℝ) - (rInfVec d₀ : ℝ)| / ((rInfVec (dOf w) : ℝ) * (rInfVec d₀ : ℝ))
          ≤ (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / (((R_disk : ℝ) ^ 2) / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hRinfDiff hnPos.le) (by positivity) hDenGe
        _ = 4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2) := by ring
    -- Slope Lipschitz bound `|chordOf (dOf w) - chordOf d₀| ≤ 32 * (n/M_dir) * n² / (R_disk * R_strip²)`!
    have hChordDiff : |chordOf (dOf w) - chordOf d₀| ≤
        32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2)) := by
      set τ_eff : ℝ := (R_strip : ℝ) / (2 * (n : ℝ))
      have hτPos : 0 < τ_eff := by positivity
      have hTauEq : 2 * (4 * ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)) / τ_eff ^ 2 =
          32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2)) := by
        dsimp only [τ_eff]; field_simp [hnPos.ne', hRdiskPos.ne', hRstripPos.ne']; ring
      dsimp only [chordOf]
      by_cases hH : isH
      · rw [if_pos hH, if_pos hH]
        have hWLe : (dOf w).2.natAbs ≤ (dOf w).1.natAbs := hP.2.2.2.2.2.2.2.mpr hH
        have hRwEq : rInfVec (dOf w) = (dOf w).1.natAbs := max_eq_left hWLe
        have hSL := osc2_slope_lip_helper hnPos hRdiskPos hRstripPos (dOf w).1 (dOf w).2 d₀.1 d₀.2
          hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.1 hD0Props.2.2.1 hWLe hH
          (by dsimp only [dOf]; have := w.1.2; have := v.1.2; omega)
          (by dsimp only [d₀, dOf]; have := w₀.1.2; have := v.1.2; omega)
          (by rwa [← hRwEq]) hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1
        have hLip := rectChordLenH_slope_lip (x₁ := x₁) (x₂ := x₂) (x := (v.1.1 : ℝ) / (n : ℝ))
          hy₁0 hy₁1 hy₂0 hy₂1 hyv0 hyv1 hτPos hSL.2.1 hSL.1 (by linarith only [hSL.2.2.1])
        calc _ ≤ 2 * |((dOf w).2 : ℝ) / ((dOf w).1 : ℝ) - (d₀.2 : ℝ) / (d₀.1 : ℝ)| / τ_eff ^ 2 := hLip
          _ ≤ 2 * (4 * ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)) / τ_eff ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSL.2.2.2 (by norm_num)) (sq_nonneg _)
          _ = _ := hTauEq
      · rw [if_neg hH, if_neg hH]
        have hV0 : d₀.1.natAbs ≤ d₀.2.natAbs := Nat.le_of_not_ge hH
        have hVW : (dOf w).1.natAbs ≤ (dOf w).2.natAbs := Nat.le_of_not_ge (mt hP.2.2.2.2.2.2.2.mp hH)
        have hRwEq : rInfVec (dOf w) = (dOf w).2.natAbs := max_eq_right hVW
        have hSL := osc2_slope_lip_helper hnPos hRdiskPos hRstripPos (dOf w).2 (dOf w).1 d₀.2 d₀.1
          hP.2.2.2.2.1 hP.2.2.2.1 hP.2.1 hD0Props.2.1 hVW hV0
          (by dsimp only [dOf]; have := w.2.2; have := v.2.2; omega)
          (by dsimp only [d₀, dOf]; have := w₀.2.2; have := v.2.2; omega)
          (by rwa [← hRwEq]) hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.1
        have hLip := rectChordLenV_slope_lip (y₁ := y₁) (y₂ := y₂) (y := (v.2.1 : ℝ) / (n : ℝ))
          hx₁0 hx₁1 hx₂0 hx₂1 hxv0 hxv1 hτPos hSL.2.1 hSL.1 (by linarith only [hSL.2.2.1])
        calc _ ≤ 2 * |((dOf w).1 : ℝ) / ((dOf w).2 : ℝ) - (d₀.1 : ℝ) / (d₀.2 : ℝ)| / τ_eff ^ 2 := hLip
          _ ≤ 2 * (4 * ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)) / τ_eff ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSL.2.2.2 (by norm_num)) (sq_nonneg _)
          _ = _ := hTauEq
    have hEqC : COf (dOf w) - C₀ =
        ((n : ℝ) / (rInfVec (dOf w) : ℝ)) * (chordOf (dOf w) - chordOf d₀) +
        ((n : ℝ) / (rInfVec (dOf w) : ℝ) - (n : ℝ) / (rInfVec d₀ : ℝ)) * chordOf d₀ := by
      dsimp only [COf, C₀]; ring
    rw [hEqC]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (div_pos hnPos hRwPos)]
      have hNDiv : (n : ℝ) / (rInfVec (dOf w) : ℝ) ≤ 2 * (n : ℝ) / (R_disk : ℝ) := by
        calc (n : ℝ) / (rInfVec (dOf w) : ℝ) ≤ (n : ℝ) / ((R_disk : ℝ) / 2) :=
              div_le_div_of_nonneg_left hnPos.le (by positivity) hRwGe
          _ = 2 * (n : ℝ) / (R_disk : ℝ) := by ring
      exact mul_le_mul hNDiv hChordDiff (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg (hChord01 d₀).1]
      exact le_trans (mul_le_mul_of_nonneg_left (hChord01 d₀).2 (abs_nonneg _)) (by rw [mul_one]; exact hInvDiff)
  -- Now prove the bound for ANY interior micro-square `ij`!
  refine ⟨M_ref, hMrefAbs, fun ij hSubC2 => ?_⟩
  have hRectSq := microSquarePts_eq_rect hn hm ij.1 ij.2
  set u₀ : ℕ := (ij.1.1 * n + m - 1) / m
  set u₁ : ℕ := ((ij.1.1 + 1) * n + m - 1) / m
  set v₀' : ℕ := (ij.2.1 * n + m - 1) / m
  set v₁' : ℕ := ((ij.2.1 + 1) * n + m - 1) / m
  set L₁ : ℕ := u₁ - u₀
  set L₂ : ℕ := v₁' - v₀'
  have hL1Ge : 1 ≤ L₁ := le_trans hNmPos hRectSq.2.2.1
  have hL2Ge : 1 ≤ L₂ := le_trans hNmPos hRectSq.2.2.2.2.1
  have hCardEq : ((microSquarePts hn hm ij.1 ij.2).card : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by
    exact_mod_cast hRectSq.2.2.2.2.2.2.2
  have hCardPos : (0 : ℝ) < (L₁ : ℝ) * (L₂ : ℝ) := mul_pos (Nat.cast_pos.mpr hL1Ge) (Nat.cast_pos.mpr hL2Ge)
  let I_lo : Fin n × Fin n → ℝ := fun w =>
    if 1 ≤ gcdVec (dOf w) ∧ gcdVec (dOf w) ≤ G_lo then (gcdVec (dOf w) : ℝ) else 0
  let I_hi : Fin n × Fin n → ℝ := fun w =>
    if 1 ≤ gcdVec (dOf w) ∧ gcdVec (dOf w) ≤ G_hi then (gcdVec (dOf w) : ℝ) else 0
  let I_mid : Fin n × Fin n → ℝ := fun w =>
    if RB2 < rInfVec (primVec (dOf w)) then (gcdVec (dOf w) : ℝ) else 0
  -- Compare `avg(I_lo)` and `avg(I_hi)` via `avg_gcd_cutoff_rect_approx`!
  have hMobGen : ∀ G : ℕ, 1 ≤ G → G ≤ G_hi →
      |(1 / ((L₁ : ℝ) * (L₂ : ℝ))) *
        (∑ w ∈ microSquarePts hn hm ij.1 ij.2,
          if 1 ≤ gcdVec (dOf w) ∧ gcdVec (dOf w) ≤ G then (gcdVec (dOf w) : ℝ) else 0) -
       (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ)) * M_K| ≤ E_mob := by
    intro G hG1 hGGhi
    have hRaw := avg_gcd_cutoff_rect_approx hn2 hG1 (le_trans hGGhi hGhiLeN) hK1 hKn
      hL1Ge hL2Ge hRectSq.1 hRectSq.2.1 v
    rw [← hRectSq.2.2.2.2.2.2.1] at hRaw
    refine le_trans hRaw ?_
    have hGR : (G : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) := le_trans (by exact_mod_cast hGGhi) hGhiLeBound
    have hL1Lo : ((n / m : ℕ) : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hRectSq.2.2.1
    have hL2Lo : ((n / m : ℕ) : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hRectSq.2.2.2.2.1
    have hL1Hi : (L₁ : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by exact_mod_cast hRectSq.2.2.2.1
    have hL2Hi : (L₂ : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by exact_mod_cast hRectSq.2.2.2.2.2.1
    have hAreaGe : ((n / m : ℕ) : ℝ) ^ 2 ≤ (L₁ : ℝ) * (L₂ : ℝ) := by rw [sq]; exact mul_le_mul hL1Lo hL2Lo hNmPosR.le (by positivity)
    have hT1 : (((G : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ))) / ((L₁ : ℝ) * (L₂ : ℝ))) * (1 + Real.log (n : ℝ)) ≤
        (((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)) * (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
        (mul_le_mul hGR (by linarith only [hL1Hi, hL2Hi]) (by positivity) (by positivity)) (sq_pos_of_pos hNmPosR) hAreaGe) (by linarith only [hLogNN])
    have hT2 : (2 * ((G : ℝ) ^ 2) * (K : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) ≤
        (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg G) hGR 2) (by norm_num)) (Nat.cast_nonneg K))
        (sq_pos_of_pos hNmPosR) hAreaGe
    have hT4 : ((G : ℝ) * (n : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) ≤
        ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hGR hnPos.le) (sq_pos_of_pos hNmPosR) hAreaGe
    dsimp only [E_mob]; linarith only [hT1, hT2, hT4]
  have hMobLo := hMobGen G_lo hGloGe1 hGloLeGhi
  have hMobHi := hMobGen G_hi (le_trans hGloGe1 hGloLeGhi) le_rfl
  set avgLo : ℝ := (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * ∑ w ∈ microSquarePts hn hm ij.1 ij.2, I_lo w
  set avgHi : ℝ := (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * ∑ w ∈ microSquarePts hn hm ij.1 ij.2, I_hi w
  have hAvgHiLe : avgHi ≤ 2 * (1 + Real.log (n : ℝ)) + E_mob := by
    have h1 := (abs_le.mp hMobHi).2
    have hHM : H_hi * M_K ≤ 2 * (1 + Real.log (n : ℝ)) := by
      have h2 := le_abs_self (H_hi * M_K)
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ H_hi)] at h2
      have h3 := mul_le_mul hHhiLe hMKAbs (abs_nonneg _) (by linarith only [hLogNN])
      linarith only [h2, h3]
    linarith only [h1, hHM]
  -- Pointwise sandwich `I_lo w ≤ I_mid w ≤ I_hi w` AND chord approximation `|pair(w) - I_mid w * C(w)| ≤ 5`!
  have hPtBound : ∀ w ∈ microSquarePts hn hm ij.1 ij.2,
      I_lo w * C₀ - (5 + δ_C * I_hi w) ≤ (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) ∧
      (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) ≤ I_hi w * C₀ + (5 + δ_C * I_hi w) := by
    intro w hwSq
    have hwC2 : w ∈ paperRefinedCellPts hn R0 M_dir c₂ := hSubC2 hwSq
    have hP := hWProps w hwC2
    have hd1Ne : (dOf w).1 ≠ 0 := by have := hP.2.1; omega
    have hd2Ne : (dOf w).2 ≠ 0 := by have := hP.2.2.1; omega
    have hdNe : dOf w ≠ (0, 0) := fun h0 => hd1Ne (congrArg Prod.fst h0)
    have hgPos : 1 ≤ gcdVec (dOf w) := gcdVec_pos_of_ne_zero hdNe
    have hMulR : rInfVec (dOf w) = gcdVec (dOf w) * rInfVec (primVec (dOf w)) := by
      conv_lhs => rw [← mul_primVec_eq (dOf w)]
      unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    have hRBiff : RB2 < rInfVec (primVec (dOf w)) ↔ gcdVec (dOf w) ≤ rInfVec (dOf w) / (RB2 + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < RB2 + 1), hMulR]
      constructor
      · intro h; exact Nat.mul_le_mul_left _ h
      · intro h; exact Nat.le_of_mul_le_mul_left h hgPos
    have hRinfNear : rInfVec d₀ - n / M_dir ≤ rInfVec (dOf w) ∧ rInfVec (dOf w) ≤ rInfVec d₀ + n / M_dir := by
      unfold rInfVec; omega
    have hSand : I_lo w ≤ I_mid w ∧ I_mid w ≤ I_hi w := by
      constructor
      · dsimp only [I_lo, I_mid]
        by_cases hRB : RB2 < rInfVec (primVec (dOf w))
        · rw [if_pos hRB]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
        · have hNotLo : ¬ (1 ≤ gcdVec (dOf w) ∧ gcdVec (dOf w) ≤ G_lo) := fun ⟨_, hle⟩ =>
            hRB (hRBiff.mpr (le_trans hle (Nat.div_le_div_right hRinfNear.1)))
          rw [if_neg hRB, if_neg hNotLo]
      · dsimp only [I_mid, I_hi]
        by_cases hRB : RB2 < rInfVec (primVec (dOf w))
        · have hGLe : gcdVec (dOf w) ≤ G_hi :=
            le_trans (hRBiff.mp hRB) (Nat.div_le_div_right hRinfNear.2)
          rw [if_pos hRB, if_pos ⟨hgPos, hGLe⟩]
        · rw [if_neg hRB]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    have hChordApp : |(band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) - I_mid w * COf (dOf w)| ≤ 5 := by
      dsimp only [I_mid]
      by_cases hRB : RB2 < rInfVec (primVec (dOf w))
      · rw [if_pos hRB, hCellRect]
        dsimp only [COf, chordOf]
        have hNe1 : (w.1.1 : ℤ) ≠ (v.1.1 : ℤ) := sub_ne_zero.mp hd1Ne
        have hNe2 : (w.2.1 : ℤ) ≠ (v.2.1 : ℤ) := sub_ne_zero.mp hd2Ne
        by_cases hH : isH
        · rw [if_pos hH, ← mul_assoc]
          have hHor : (dOf w).2.natAbs ≤ (dOf w).1.natAbs := hP.2.2.2.2.2.2.2.mpr hH
          exact card_collinear_rect_approx_chord_H hn hx₁0 hx₂1 hy₁0 hy₂1 v w hNe1 hNe2 hHor hRB
        · rw [if_neg hH, ← mul_assoc]
          have hVer : (dOf w).1.natAbs ≤ (dOf w).2.natAbs := Nat.le_of_not_ge (mt hP.2.2.2.2.2.2.2.mp hH)
          exact card_collinear_rect_approx_chord_V hn hx₁0 hx₂1 hy₁0 hy₂1 v w hNe1 hNe2 hVer hRB
      · rw [if_neg hRB, zero_mul, sub_zero]
        have hCnt0 : band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} = 0 := by
          rw [band3CollinearPairs_symm RB2 v]
          unfold band3CollinearPairs
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨u₁, u₂⟩ hProd hPred
          have hu1 : u₁ = w := Finset.mem_singleton.mp (Finset.mem_product.mp hProd).1
          subst hu1; exact hRB hPred.2.2.2.2
        rw [hCnt0, Nat.cast_zero, abs_zero]; norm_num
    have hImidNN : 0 ≤ I_mid w := by dsimp only [I_mid]; split_ifs <;> positivity
    have hCD := hCDiff w hwC2
    have hProdDiff : |I_mid w * COf (dOf w) - I_mid w * C₀| ≤ δ_C * I_hi w := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hImidNN]
      calc I_mid w * |COf (dOf w) - C₀| ≤ I_hi w * δ_C := mul_le_mul hSand.2 hCD (abs_nonneg _) (le_trans hImidNN hSand.2)
        _ = δ_C * I_hi w := mul_comm _ _
    have h1 := abs_le.mp hChordApp
    have h2 := abs_le.mp hProdDiff
    have h3 : I_lo w * C₀ ≤ I_mid w * C₀ := mul_le_mul_of_nonneg_right hSand.1 hC0NN
    have h4 : I_mid w * C₀ ≤ I_hi w * C₀ := mul_le_mul_of_nonneg_right hSand.2 hC0NN
    exact ⟨by linarith only [h1.1, h2.1, h3], by linarith only [h1.2, h2.2, h4]⟩
  -- Average `hPtBound` over `w ∈ microSquarePts hn hm ij.1 ij.2`!
  rw [hCardEq]
  have hAvgLo : avgLo * C₀ - (5 + δ_C * avgHi) ≤
      (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * ∑ w ∈ microSquarePts hn hm ij.1 ij.2,
        (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) := by
    have hSum := Finset.sum_le_sum fun w hw => (hPtBound w hw).1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hCardEq] at hSum
    have hMul := mul_le_mul_of_nonneg_left hSum (div_nonneg zero_le_one hCardPos.le)
    have hCancel : (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * (((L₁ : ℝ) * (L₂ : ℝ)) * 5) = 5 := by
      rw [← mul_assoc, one_div_mul_cancel hCardPos.ne', one_mul]
    have hEqL : (1 / ((L₁ : ℝ) * (L₂ : ℝ))) *
          ((∑ w ∈ microSquarePts hn hm ij.1 ij.2, I_lo w) * C₀ -
            ((L₁ : ℝ) * (L₂ : ℝ) * 5 + δ_C * ∑ w ∈ microSquarePts hn hm ij.1 ij.2, I_hi w)) =
        avgLo * C₀ - (5 + δ_C * avgHi) := by
      rw [mul_sub, mul_add, hCancel]
      dsimp only [avgLo, avgHi]
      ring
    exact hEqL ▸ hMul
  have hAvgHi : (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * ∑ w ∈ microSquarePts hn hm ij.1 ij.2,
        (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) ≤
      avgHi * C₀ + (5 + δ_C * avgHi) := by
    have hSum := Finset.sum_le_sum fun w hw => (hPtBound w hw).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hCardEq] at hSum
    have hMul := mul_le_mul_of_nonneg_left hSum (div_nonneg zero_le_one hCardPos.le)
    have hCancel : (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * (((L₁ : ℝ) * (L₂ : ℝ)) * 5) = 5 := by
      rw [← mul_assoc, one_div_mul_cancel hCardPos.ne', one_mul]
    have hEqR : (1 / ((L₁ : ℝ) * (L₂ : ℝ))) *
          ((∑ w ∈ microSquarePts hn hm ij.1 ij.2, I_hi w) * C₀ +
            ((L₁ : ℝ) * (L₂ : ℝ) * 5 + δ_C * ∑ w ∈ microSquarePts hn hm ij.1 ij.2, I_hi w)) =
        avgHi * C₀ + (5 + δ_C * avgHi) := by
      rw [mul_add, mul_add, hCancel]
      dsimp only [avgHi]
      ring
    exact hEqR ▸ hMul
  -- Combine `avgLo ≥ H_lo * M_K - E_mob`, `avgHi ≤ H_hi * M_K + E_mob`, and `|(H_hi - H_lo) * M_K| ≤ 2 * (H_hi - H_lo)`!
  have hHdiffNN : 0 ≤ H_hi - H_lo := by
    have hSub : Finset.Icc 1 G_lo ⊆ Finset.Icc 1 G_hi := Finset.Icc_subset_Icc le_rfl hGloLeGhi
    have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun _ _ _ => by positivity : ∀ g ∈ Finset.Icc 1 G_hi, g ∉ Finset.Icc 1 G_lo → (0 : ℝ) ≤ 1 / (g : ℝ))
    change 0 ≤ (∑ g ∈ Finset.Icc 1 G_hi, (1 : ℝ) / (g : ℝ)) - (∑ g ∈ Finset.Icc 1 G_lo, (1 : ℝ) / (g : ℝ))
    linarith only [hLe]
  have hHMK : (H_hi - H_lo) * M_K ≤ 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)) := by
    have h1 := le_abs_self ((H_hi - H_lo) * M_K)
    rw [abs_mul, abs_of_nonneg hHdiffNN] at h1
    have h2 := mul_le_mul hHdiff hMKAbs (abs_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hLoFinal : M_ref - C₀ * E_mob ≤ avgLo * C₀ := by
    have h1 := (abs_le.mp hMobLo).1
    have h2 := mul_le_mul_of_nonneg_right (show H_lo * M_K - E_mob ≤ avgLo by linarith only [h1]) hC0NN
    change C₀ * (H_lo * M_K) - C₀ * E_mob ≤ avgLo * C₀
    linarith only [h2, show (H_lo * M_K - E_mob) * C₀ = C₀ * (H_lo * M_K) - C₀ * E_mob by ring]
  have hHiFinal : avgHi * C₀ ≤ M_ref + C₀ * (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) := by
    have h1 := (abs_le.mp hMobHi).2
    have h2 : avgHi ≤ H_lo * M_K + (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) := by
      have hEq : H_hi * M_K = H_lo * M_K + (H_hi - H_lo) * M_K := by ring
      linarith only [h1, hHMK, hEq]
    have h3 := mul_le_mul_of_nonneg_right h2 hC0NN
    change avgHi * C₀ ≤ C₀ * (H_lo * M_K) + C₀ * (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))
    linarith only [h3, show (H_lo * M_K + (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))) * C₀ =
        C₀ * (H_lo * M_K) + C₀ * (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) by ring]
  have hDeltaHi : δ_C * avgHi ≤ δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) :=
    mul_le_mul_of_nonneg_left hAvgHiLe hDeltaCNN
  have hC0Err : C₀ * (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) ≤
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) :=
    mul_le_mul_of_nonneg_right hC0Le (by positivity)
  have hC0Emob : C₀ * E_mob ≤ (2 * (n : ℝ) / (R_disk : ℝ)) *
      (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) := by
    have h1 : C₀ * E_mob ≤ C₀ * (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC0NN
    linarith only [h1, hC0Err]
  exact abs_le.mpr ⟨by dsimp only [E_good_pt]; linarith only [hAvgLo, hLoFinal, hDeltaHi, hC0Emob],
    by dsimp only [E_good_pt]; linarith only [hAvgHi, hHiFinal, hDeltaHi, hC0Err]⟩

/-! ### 3. Good-Cell `2 * N₂`-Cancellation, Full 6-Region Assembly & `exists_Mdir_osc2_bound` -/

/-- Helper: whenever `3 * m ≤ n`, `egloScaleB n m ≤ 2 * ((n / m : ℕ) : ℝ) ^ 2`. -/
lemma egloScaleB_le_two_mul_sq_div {n m : ℕ} (hm : 0 < m) (h3m : 3 * m ≤ n) :
    egloScaleB n m ≤ 2 * (((n / m : ℕ) : ℝ) ^ 2) := by
  have hq3 : 3 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr h3m
  have hNat : (n / m + 1) ^ 2 ≤ 2 * (n / m) ^ 2 := by nlinarith
  unfold egloScaleB
  exact_mod_cast hNat

/-- Helper: whenever `m ≤ n`, `egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2)`. -/
lemma egloScaleB_le_four_mul_sq_div {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
  have h1 : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hLe : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by
    have hDiv : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    have h1R : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hmn)
    push_cast; linarith
  unfold egloScaleB
  have hSq : (((n / m + 1 : ℕ) : ℝ) ^ 2) ≤ (2 * ((n : ℝ) / (m : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hLe 2
  have hCast : ((((n / m + 1) ^ 2 : ℕ) : ℝ)) = ((n / m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hCast]
  linarith [show (2 * ((n : ℝ) / (m : ℝ))) ^ 2 = 4 * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) by ring]

/-- Helper: `microSubCellPts ⟨c, i, j⟩ = microSquarePts i j` whenever `microSquarePts i j ⊆ cellPts c`. -/
lemma microSubCellPts_eq_square_of_subset {n R0 M_dir m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (c : PaperRefinedCell R0) (i j : Fin m)
    (hSub : microSquarePts hn hm i j ⊆ paperRefinedCellPts hn R0 M_dir c) :
    microSubCellPts hn R0 M_dir hm ⟨c, i, j⟩ = microSquarePts hn hm i j := by
  ext w
  rw [mem_microSubCellPts_iff]
  constructor
  · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h.2⟩
  · intro hw
    have hSq : microSquareOfPt hn hm w = (i, j) := (Finset.mem_filter.mp hw).2
    exact ⟨hSub hw, hSq⟩

set_option maxHeartbeats 1200000 in
/-- **GOOD-CELL EXACT `2 * N₂`-CANCELLATION BOUND (`osc2_goodCell_int_sum_le`)**:
    For ANY good cell `c₂` (`isGoodOsc2Cell hn M_dir R_disk R_strip v₀ c₂`), the interior micro-square
    contribution cancels `1 / N₂` identically via `egloScaleB * intSq.card ≤ 2 * N₂` (ZERO `a_min` needed!). -/
theorem osc2_goodCell_int_sum_le {n m R0 M_dir RB2 K R_disk R_strip : ℕ}
    (hn2 : 2 ≤ n) (hR0 : 1 ≤ R0) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (hm : 0 < m) (h3m : 3 * m ≤ n) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hRstrip : 1 ≤ R_strip) (hDiam : 4 * (n / M_dir + n / m + 1) ≤ R_strip)
    (hSep : 4 * R_strip + 2 * (n / m) + 2 ≤ R_disk)
    (hDiskRB : 4 * (RB2 + 1) ≤ R_disk)
    (B₃ : MicroSubCell R0 m) (v₀ : Fin n × Fin n)
    (hv₀ : v₀ ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃)
    (c₂ : PaperRefinedCell R0)
    (hGood : isGoodOsc2Cell (by omega : 0 < n) M_dir R_disk R_strip v₀ c₂) :
    let hn : 0 < n := by omega
    let intSq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂
    let bdySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty ∧
      ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
    let E_mob : ℝ :=
      (((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)) * (1 + Real.log (n : ℝ)) +
      (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) +
      (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
      ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2)
    let δ_C : ℝ :=
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2))) +
      4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2)
    let E_good_pt : ℝ :=
      5 + δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) +
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))
    egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSq,
        |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
         egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)| ≤
      4 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
        ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * E_good_pt +
      2 * egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySq,
        egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
      2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
        (bdySq.card : ℝ) * egloScaleB n m * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
  intro hn intSq bdySq E_mob δ_C E_good_pt
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hRdiskPos : (0 : ℝ) < (R_disk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hGood.1)
  have hNmPos : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  set N2 : ℝ := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
  have hDisjSub : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hNe =>
    microSubCellPts_disjoint hn R0 M_dir hm fun hEq =>
      hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
  have hDisjIB : Disjoint intSq bdySq := by
    rw [Finset.disjoint_left]; intro ij h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hIntEq : ∀ ij ∈ intSq, microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = microSquarePts hn hm ij.1 ij.2 :=
    fun ij hij => microSubCellPts_eq_square_of_subset hn hm c₂ ij.1 ij.2 (Finset.mem_filter.mp hij).2
  have hIntCardGe : ∀ ij ∈ intSq, ((n / m : ℕ) : ℝ) ^ 2 ≤ ((microSquarePts hn hm ij.1 ij.2).card : ℝ) := by
    intro ij _
    have hR := microSquarePts_eq_rect hn hm ij.1 ij.2
    have h1 : (n / m) * (n / m) ≤ (microSquarePts hn hm ij.1 ij.2).card := by
      rw [hR.2.2.2.2.2.2.2]; exact Nat.mul_le_mul hR.2.2.1 hR.2.2.2.2.1
    rw [sq]; exact_mod_cast h1
  have hIntCardPos : ∀ ij ∈ intSq, (0 : ℝ) < ((microSquarePts hn hm ij.1 ij.2).card : ℝ) := fun ij hij =>
    lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hNmPos)) (hIntCardGe ij hij)
  -- Exact partition `N2 = S_int + S_bdy`!
  set S_int : ℝ := ∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ)
  set S_bdy : ℝ := ∑ ij ∈ bdySq, ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)
  have hN2Eq : N2 = S_int + S_bdy := by
    have hBi := biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c₂
    have hCardAll : (paperRefinedCellPts hn R0 M_dir c₂).card =
        ∑ ij : Fin m × Fin m, (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card := by
      rw [← hBi, Finset.card_biUnion hDisjSub]
    have hCast : N2 = ∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
      dsimp only [N2]; rw [hCardAll, Nat.cast_sum]
    have hSubZero : ∀ ij : Fin m × Fin m, ij ∉ intSq ∪ bdySq →
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) = 0 := by
      intro ij hij
      have hNotI : ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂) := fun h =>
        hij (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, h⟩))
      have hNotB : ¬ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty := fun h =>
        hij (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, h, hNotI⟩))
      rw [Finset.not_nonempty_iff_eq_empty.mp hNotB, Finset.card_empty, Nat.cast_zero]
    rw [hCast, ← Finset.sum_subset (Finset.subset_univ (intSq ∪ bdySq)) (fun ij _ hij => hSubZero ij hij),
        Finset.sum_union hDisjIB]
    congr 1
    exact Finset.sum_congr rfl fun ij hij => by rw [hIntEq ij hij]
  -- Exact `2 * N2` cancellation: `egloScaleB * intSq.card ≤ 2 * S_int ≤ 2 * N2`!
  have hScaleIntLe : egloScaleB n m * (intSq.card : ℝ) ≤ 2 * N2 := by
    have hSc2 := egloScaleB_le_two_mul_sq_div hm h3m
    have hSum : egloScaleB n m * (intSq.card : ℝ) ≤ 2 * S_int := by
      calc egloScaleB n m * (intSq.card : ℝ)
          = ∑ _ij ∈ intSq, egloScaleB n m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ ij ∈ intSq, 2 * ((microSquarePts hn hm ij.1 ij.2).card : ℝ) :=
            Finset.sum_le_sum fun ij hij => le_trans hSc2 (mul_le_mul_of_nonneg_left (hIntCardGe ij hij) zero_le_two)
        _ = 2 * S_int := (Finset.mul_sum _ _ _).symm
    have hSbdyNN : 0 ≤ S_bdy := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hSbdyLe : S_bdy ≤ (bdySq.card : ℝ) * egloScaleB n m := by
    calc S_bdy ≤ ∑ _ij ∈ bdySq, egloScaleB n m :=
          Finset.sum_le_sum fun ij _ => microSubCellPts_card_le_egloScaleB hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩
      _ = (bdySq.card : ℝ) * egloScaleB n m := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Per `(K₁, v ∈ B₃)` bound via `osc2_goodMicroSq_approx`!
  have hPerK1 : ∀ K₁ : FixedMacroKey,
      egloScaleB n m * ∑ ij ∈ intSq,
        |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
         egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2| ≤
      4 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * N2 * E_good_pt +
      2 * egloScaleB n m * ∑ ij ∈ bdySq, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
      2 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * S_bdy *
        ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
    intro K₁
    -- Pull `∑ v ∈ B₃` outside the absolute value!
    let A_pt : (Fin n × Fin n) → (Fin m × Fin m) → ℝ := fun v ij =>
      (1 / ((microSquarePts hn hm ij.1 ij.2).card : ℝ)) *
        ∑ w ∈ microSquarePts hn hm ij.1 ij.2,
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ)
    let T_pt : (Fin n × Fin n) → ℝ := fun v =>
      (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    have hT2Eq : ∀ ij ∈ intSq,
        egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ =
        ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, A_pt v ij := by
      intro ij hij
      unfold egloT2Macro
      rw [hIntEq ij hij, if_neg (hIntCardPos ij hij).ne', Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hSing : (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSquarePts hn hm ij.1 ij.2) : ℝ) =
          ∑ w ∈ microSquarePts hn hm ij.1 ij.2,
            (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) := by
        have hBi := band3CollinearPairs_biUnion RB2 v
          ({0} : Finset (Fin 1)) (fun _ => fixedMacroCellPts hn K₁) (by simp)
          (microSquarePts hn hm ij.1 ij.2) (fun w => {w}) (fun a _ b _ hNe => Finset.disjoint_singleton.mpr hNe)
        rw [Finset.singleton_biUnion, Finset.biUnion_singleton_eq_self] at hBi
        simp only [Finset.sum_singleton] at hBi; exact hBi
      dsimp only [A_pt]; rw [hSing]; ring
    have hBTripEq : egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2 =
        ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, T_pt v / N2 := by
      unfold egloBTripMacro; rw [Finset.sum_div]
    have hAbsSwap : (∑ ij ∈ intSq,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) ≤
        ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ ij ∈ intSq, |A_pt v ij - T_pt v / N2| := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ij hij => ?_
      rw [hT2Eq ij hij, hBTripEq, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    -- Bound for each fixed `v ∈ B₃`!
    have hPerV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        egloScaleB n m * ∑ ij ∈ intSq, |A_pt v ij - T_pt v / N2| ≤
        4 * N2 * E_good_pt +
        2 * ∑ ij ∈ bdySq,
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) +
        2 * S_bdy * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
      intro v hv
      have hvClose : rInfVec ((v.1.1 : ℤ) - (v₀.1.1 : ℤ), (v.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ n / m := by
        have hD := microSubCellPts_coord_diff_le hn R0 M_dir hm B₃ hv hv₀
        unfold rInfVec
        have hx : ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ n / m := by
          have := abs_le.mp hD.1; omega
        have hy : ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ n / m := by
          have := abs_le.mp hD.2; omega
        exact max_le hx hy
      obtain ⟨M_ref, hMrefAbs, hMrefApp⟩ := osc2_goodMicroSq_approx hn2 hR0 hM hRB2 hm (by omega) hK1 hKn
        hRstrip hDiam hSep hDiskRB v₀ v hvClose K₁ c₂ hGood
      -- Partition `T_pt v` into `intSq` + `bdySq`!
      have hTptDecomp : T_pt v =
          (∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * A_pt v ij) +
          (∑ ij ∈ bdySq, (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁)
            (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) := by
        have hBi := band3CollinearPairs_biUnion RB2 v
          ({0} : Finset (Fin 1)) (fun _ => fixedMacroCellPts hn K₁) (by simp)
          (Finset.univ : Finset (Fin m × Fin m)) (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) hDisjSub
        rw [Finset.singleton_biUnion, biUnion_microSubCellPts_eq_cell] at hBi
        simp only [Finset.sum_singleton] at hBi
        have hSubZero : ∀ ij : Fin m × Fin m, ij ∉ intSq ∪ bdySq →
            (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) = 0 := by
          intro ij hij
          have hNotI : ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂) := fun h =>
            hij (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, h⟩))
          have hNotB : ¬ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty := fun h =>
            hij (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, h, hNotI⟩))
          have hEmp := Finset.not_nonempty_iff_eq_empty.mp hNotB
          unfold band3CollinearPairs; rw [hEmp, Finset.product_empty]; simp
        dsimp only [T_pt]
        rw [hBi, ← Finset.sum_subset (Finset.subset_univ (intSq ∪ bdySq)) (fun ij _ hij => hSubZero ij hij),
            Finset.sum_union hDisjIB]
        congr 1
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [hIntEq ij hij]
        have hSing : (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSquarePts hn hm ij.1 ij.2) : ℝ) =
            ∑ w ∈ microSquarePts hn hm ij.1 ij.2,
              (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) {w} : ℝ) := by
          have hBi2 := band3CollinearPairs_biUnion RB2 v
            ({0} : Finset (Fin 1)) (fun _ => fixedMacroCellPts hn K₁) (by simp)
            (microSquarePts hn hm ij.1 ij.2) (fun w => {w}) (fun a _ b _ hNe => Finset.disjoint_singleton.mpr hNe)
          rw [Finset.singleton_biUnion, Finset.biUnion_singleton_eq_self] at hBi2
          simp only [Finset.sum_singleton] at hBi2; exact hBi2
        dsimp only [A_pt]; rw [hSing]
        field_simp [(hIntCardPos ij hij).ne']
      -- Bound `|T_pt v / N2 - M_ref|`!
      set BdyV : ℝ := ∑ ij ∈ bdySq,
        (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)
      have hTdivDiff : |T_pt v / N2 - M_ref| ≤ E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref| := by
        have hEq : T_pt v / N2 - M_ref =
            ((∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * (A_pt v ij - M_ref)) +
              (BdyV - S_bdy * M_ref)) / N2 := by
          have hExpand : ∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * (A_pt v ij - M_ref) =
              (∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * A_pt v ij) - S_int * M_ref := by
            simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          calc T_pt v / N2 - M_ref = (T_pt v - N2 * M_ref) / N2 := by field_simp [hN2Pos.ne']
            _ = _ := by rw [hExpand, hTptDecomp, hN2Eq]; ring
        rw [hEq, abs_div, abs_of_pos hN2Pos]
        have hIntSum : |∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * (A_pt v ij - M_ref)| ≤
            S_int * E_good_pt := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ ij ∈ intSq, |((microSquarePts hn hm ij.1 ij.2).card : ℝ) * (A_pt v ij - M_ref)|
              ≤ ∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * E_good_pt := by
                refine Finset.sum_le_sum fun ij hij => ?_
                rw [abs_mul, abs_of_pos (hIntCardPos ij hij)]
                exact mul_le_mul_of_nonneg_left (hMrefApp ij (Finset.mem_filter.mp hij).2) (hIntCardPos ij hij).le
            _ = S_int * E_good_pt := (Finset.sum_mul _ _ _).symm
        have hSIntLeN2 : S_int ≤ N2 := by
          have : 0 ≤ S_bdy := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _; linarith
        have hBdyVNN : 0 ≤ BdyV := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hSbdyNN : 0 ≤ S_bdy := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hEmobNN : 0 ≤ E_mob := by dsimp only [E_mob]; positivity
        have hDeltaCNN : 0 ≤ δ_C := by dsimp only [δ_C]; positivity
        have hEgoodNN : 0 ≤ E_good_pt := by
          dsimp only [E_good_pt]
          exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg hDeltaCNN (by linarith)))
            (mul_nonneg (by positivity) (add_nonneg hEmobNN (by positivity)))
        have hNum : |(∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * (A_pt v ij - M_ref)) +
              (BdyV - S_bdy * M_ref)| ≤ N2 * E_good_pt + BdyV + S_bdy * |M_ref| := by
          have h1 := abs_add_le (∑ ij ∈ intSq, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) * (A_pt v ij - M_ref))
            (BdyV - S_bdy * M_ref)
          have h2 := abs_sub BdyV (S_bdy * M_ref)
          rw [abs_of_nonneg hBdyVNN, abs_mul, abs_of_nonneg hSbdyNN] at h2
          have h3 : S_int * E_good_pt ≤ N2 * E_good_pt := mul_le_mul_of_nonneg_right hSIntLeN2 hEgoodNN
          linarith
        calc _ ≤ (N2 * E_good_pt + BdyV + S_bdy * |M_ref|) / N2 := div_le_div_of_nonneg_right hNum hN2Pos.le
          _ = E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref| := by field_simp [hN2Pos.ne']
      -- Pointwise on each `ij ∈ intSq`, `|A_pt v ij - T_pt v / N2| ≤ 2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref|`!
      have hEachSq : ∀ ij ∈ intSq, |A_pt v ij - T_pt v / N2| ≤
          2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref| := fun ij hij => by
        have h1 := hMrefApp ij (Finset.mem_filter.mp hij).2
        have hTri := abs_sub_le (A_pt v ij) M_ref (T_pt v / N2)
        rw [abs_sub_comm M_ref (T_pt v / N2)] at hTri
        linarith
      have hSumInt : egloScaleB n m * ∑ ij ∈ intSq, |A_pt v ij - T_pt v / N2| ≤
          (egloScaleB n m * (intSq.card : ℝ)) * (2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref|) := by
        calc egloScaleB n m * ∑ ij ∈ intSq, |A_pt v ij - T_pt v / N2|
            ≤ egloScaleB n m * ∑ _ij ∈ intSq, (2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref|) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEachSq) (egloScaleB_pos n m).le
          _ = (egloScaleB n m * (intSq.card : ℝ)) * (2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref|) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hBdyVNN : 0 ≤ BdyV := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hSbdyNN : 0 ≤ S_bdy := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hEmobNN : 0 ≤ E_mob := by dsimp only [E_mob]; positivity
      have hDeltaCNN : 0 ≤ δ_C := by dsimp only [δ_C]; positivity
      have hEgoodNN : 0 ≤ E_good_pt := by
        dsimp only [E_good_pt]
        exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg hDeltaCNN (by linarith)))
          (mul_nonneg (by positivity) (add_nonneg hEmobNN (by positivity)))
      have hCancel : (egloScaleB n m * (intSq.card : ℝ)) * (2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref|) ≤
          4 * N2 * E_good_pt + 2 * BdyV + 2 * S_bdy * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
        have hRHS0 : 0 ≤ 2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref| :=
          add_nonneg (add_nonneg (mul_nonneg zero_le_two hEgoodNN) (div_nonneg hBdyVNN hN2Pos.le))
            (mul_nonneg (div_nonneg hSbdyNN hN2Pos.le) (abs_nonneg _))
        have h1 := mul_le_mul_of_nonneg_right hScaleIntLe hRHS0
        have h2 : (2 * N2) * (2 * E_good_pt + BdyV / N2 + (S_bdy / N2) * |M_ref|) =
            4 * N2 * E_good_pt + 2 * BdyV + 2 * S_bdy * |M_ref| := by
          field_simp [hN2Pos.ne']; ring
        have h3 : 2 * S_bdy * |M_ref| ≤ 2 * S_bdy * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hMrefAbs (mul_nonneg zero_le_two hSbdyNN)
        linarith
      exact le_trans hSumInt hCancel
    -- Sum `hPerV` over `v ∈ B₃` and convert `∑ v, BdyV` into `≤ egloScaleB * ∑ ij ∈ bdySq, egloT2Macro`!
    have hBdySumConvert :
        (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ ij ∈ bdySq,
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁)
            (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) ≤
        egloScaleB n m * ∑ ij ∈ bdySq, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun ij hij => ?_
      have hNe : (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty := (Finset.mem_filter.mp hij).2.1
      have hCPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hNe)
      have hT2 : egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ =
          (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁)
              (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) /
          ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
        unfold egloT2Macro; rw [if_neg hCPos.ne']
      rw [hT2]
      have hCardLe := microSubCellPts_card_le_egloScaleB hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩
      have hSumNN : 0 ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁)
            (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hEq1 : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁)
              (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) =
          ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) *
            ((∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁)
                (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) /
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
        field_simp [hCPos.ne']
      conv_lhs => rw [hEq1]
      exact mul_le_mul_of_nonneg_right hCardLe (div_nonneg hSumNN hCPos.le)
    calc egloScaleB n m * ∑ ij ∈ intSq,
            |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2|
        ≤ egloScaleB n m * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ ij ∈ intSq, |A_pt v ij - T_pt v / N2| :=
          mul_le_mul_of_nonneg_left hAbsSwap (egloScaleB_pos n m).le
      _ = ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, egloScaleB n m * ∑ ij ∈ intSq, |A_pt v ij - T_pt v / N2| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (4 * N2 * E_good_pt +
             2 * ∑ ij ∈ bdySq,
               (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) +
             2 * S_bdy * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) :=
          Finset.sum_le_sum hPerV
      _ = ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * (4 * N2 * E_good_pt) +
          2 * (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ ij ∈ bdySq,
            (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) +
          ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
            (2 * S_bdy * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ 4 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * N2 * E_good_pt +
          2 * egloScaleB n m * ∑ ij ∈ bdySq, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
          2 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * S_bdy *
            ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
          linarith
  -- Sum `hPerK1` over `K₁ : FixedMacroKey` and apply `hSbdyLe`!
  rw [Finset.mul_sum]
  calc ∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ intSq,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2|
      ≤ ∑ K₁ : FixedMacroKey,
          (4 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * N2 * E_good_pt +
           2 * egloScaleB n m * ∑ ij ∈ bdySq, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
           2 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * S_bdy *
             ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) :=
        Finset.sum_le_sum fun K₁ _ => hPerK1 K₁
    _ = 4 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * N2 * E_good_pt +
        2 * egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySq, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
        2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * S_bdy *
          ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ _ := by
        have h3 : 2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * S_bdy *
              ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) ≤
            2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
              ((bdySq.card : ℝ) * egloScaleB n m) * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
          have hPre : 0 ≤ 2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) := by positivity
          have hPost : 0 ≤ (4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSbdyLe hPre) hPost
        linarith

set_option maxHeartbeats 1600000 in
/-- **FULL 6-REGION GEOMETRIC OSCILLATION SUM BOUND (`osc2_total_geom_sum_le`)**:
    Combines `osc2_bdy_sum_le`, `osc2_badRegion_sum_le` (at `(2 R_disk, 2 R_strip)`), and
    `osc2_goodCell_int_sum_le` across ALL cells `c₂ ∈ A_act ⊆ paperRefinedCellFinset R0 M_dir`! -/
theorem osc2_total_geom_sum_le {n m R0 M_dir RB2 K R_bdy R_disk R_strip : ℕ}
    (hn2 : 2 ≤ n) (hR0 : 1 ≤ R0) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (hm : 0 < m) (h3m : 3 * m ≤ n) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hRbdy : 1 ≤ R_bdy) (hRstrip : 1 ≤ R_strip)
    (hDiam : 4 * (n / M_dir + n / m + 1) ≤ R_strip)
    (hSep : 4 * R_strip + 2 * (n / m) + 2 ≤ R_disk)
    (hDiskRB : 4 * (RB2 + 1) ≤ R_disk)
    (A_act : Finset (PaperRefinedCell R0))
    (hActSub : A_act ⊆ paperRefinedCellFinset R0 M_dir)
    {N2_min : ℝ} (hN2MinPos : 0 < N2_min)
    (hN2Min : ∀ c₂ ∈ A_act, N2_min ≤ ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ))
    (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)
    let K_ref : ℕ := (paperRefinedCellFinset R0 M_dir).card
    let E_bdy_raw : ℝ :=
      (K_ref : ℝ) *
        (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 *
          (8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
         (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) *
          (((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))
    let E_bad_pt : ℝ :=
      (8 * (n : ℝ) * ((4 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
      (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) *
        ((2 * (n : ℝ) / (R_disk : ℝ)) *
          (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))
    let E_mob : ℝ :=
      (((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)) * (1 + Real.log (n : ℝ)) +
      (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) +
      (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
      ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2)
    let δ_C : ℝ :=
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2))) +
      4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2)
    let E_good_pt : ℝ :=
      5 + δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) +
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))
    let nonEmptySq : PaperRefinedCell R0 → Finset (Fin m × Fin m) := fun c₂ =>
      (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
    (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey,
      egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
        |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
         egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
      3 * egloScaleB n m * E_bdy_raw +
      (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) * egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) +
      4 * egloScaleB n m * E_bad_pt +
      4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) * E_good_pt +
      2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
        ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
  intro hn K_bdy K_ref E_bdy_raw E_bad_pt E_mob δ_C E_good_pt nonEmptySq
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hRdiskPos : (0 : ℝ) < (R_disk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRstripPos : (0 : ℝ) < (R_strip : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRbdyPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr hRbdy
  have hScPos : 0 < egloScaleB n m := egloScaleB_pos n m
  have hNmPos : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hEbdyNN : 0 ≤ E_bdy_raw := by dsimp only [E_bdy_raw]; positivity
  have hEbadNN : 0 ≤ E_bad_pt := by dsimp only [E_bad_pt]; positivity
  have hEmobNN : 0 ≤ E_mob := by dsimp only [E_mob]; positivity
  have hDeltaCNN : 0 ≤ δ_C := by dsimp only [δ_C]; positivity
  have hEgoodNN : 0 ≤ E_good_pt := by
    dsimp only [E_good_pt]
    exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg hDeltaCNN (by linarith)))
      (mul_nonneg (by positivity) (add_nonneg hEmobNN (by positivity)))
  -- Empty `B₃` edge case (`egloT2Macro = 0` and `egloBTripMacro = 0`)!
  by_cases hB3Emp : ¬ (microSubCellPts hn R0 M_dir hm B₃).Nonempty
  · have hEmp : microSubCellPts hn R0 M_dir hm B₃ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB3Emp
    have hZ : ∀ (c₂ : PaperRefinedCell R0) (K₁ : FixedMacroKey) (ij : Fin m × Fin m),
        |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
         egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)| = 0 := by
      intro c₂ K₁ ij
      have h1 : egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ = 0 := by
        unfold egloT2Macro; rw [hEmp]; simp
      have h2 : egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ = 0 := by
        unfold egloBTripMacro; rw [hEmp]; simp
      rw [h1, h2, zero_div, sub_zero, abs_zero]
    simp only [hZ, Finset.sum_const_zero, mul_zero]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) hScPos.le) hEbadNN))
      (mul_nonneg (by positivity) hEgoodNN)) (by positivity)
  push Not at hB3Emp
  let v₀ : Fin n × Fin n := hB3Emp.choose
  have hv₀ : v₀ ∈ microSubCellPts hn R0 M_dir hm B₃ := hB3Emp.choose_spec
  let intSqOf : PaperRefinedCell R0 → Finset (Fin m × Fin m) := fun c₂ =>
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂
  let bdySqOf : PaperRefinedCell R0 → Finset (Fin m × Fin m) := fun c₂ =>
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty ∧
      ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
  have hSplitSq : ∀ c₂ : PaperRefinedCell R0, nonEmptySq c₂ = intSqOf c₂ ∪ bdySqOf c₂ ∧ Disjoint (intSqOf c₂) (bdySqOf c₂) := by
    intro c₂
    refine ⟨?_, ?_⟩
    · ext ij; simp only [nonEmptySq, intSqOf, bdySqOf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hNe; by_cases hSub : microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂
        · exact Or.inl hSub
        · exact Or.inr ⟨hNe, hSub⟩
      · rintro (hSub | ⟨hNe, _⟩)
        · rw [microSubCellPts_eq_square_of_subset hn hm c₂ ij.1 ij.2 hSub]
          have hR := microSquarePts_eq_rect hn hm ij.1 ij.2
          have hCardPos : 0 < (microSquarePts hn hm ij.1 ij.2).card := by
            rw [hR.2.2.2.2.2.2.2]; exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_trans hNmPos hR.2.2.1))
              (lt_of_lt_of_le Nat.zero_lt_one (le_trans hNmPos hR.2.2.2.2.1))
          exact Finset.card_pos.mp hCardPos
        · exact hNe
    · rw [Finset.disjoint_left]; intro ij h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hBdyCard : ∀ c₂ : PaperRefinedCell R0, ((bdySqOf c₂).card : ℝ) ≤ (K_bdy : ℝ) * (m : ℝ) := fun c₂ => by
    have hSub : bdySqOf c₂ ⊆
        (((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
          ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)) := by
      intro ij hij
      rcases (Finset.mem_filter.mp hij).2 with ⟨hNe, hNotSub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNe⟩, hNotSub⟩
    have hLe : (bdySqOf c₂).card ≤ K_bdy * m := le_trans (Finset.card_le_card hSub) (card_bdySq_in_cell_le hn R0 hM hm c₂)
    exact_mod_cast hLe
  have hBdySumAll : (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
        egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤ E_bdy_raw := by
    have hT2NN : ∀ (c₂ : PaperRefinedCell R0) (K₁ : FixedMacroKey) (ij : Fin m × Fin m),
        0 ≤ egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ := fun c₂ K₁ ij => by
      unfold egloT2Macro; dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hActSub fun c₂ _ _ =>
      Finset.sum_nonneg fun K₁ _ => Finset.sum_nonneg fun ij _ => hT2NN c₂ K₁ ij)
      (osc2_bdy_sum_le hn2 hM hRB2 hm (by omega) hRbdy B₃)
  -- Split `LHS` into `bdySq` + `intSq` (then `intSq` into `good` + `bad` cells)!
  let goodCells := A_act.filter fun c₂ => isGoodOsc2Cell hn M_dir R_disk R_strip v₀ c₂
  let badCells := A_act.filter fun c₂ => ¬ isGoodOsc2Cell hn M_dir R_disk R_strip v₀ c₂
  have hPartAct : A_act = goodCells ∪ badCells ∧ Disjoint goodCells badCells := by
    refine ⟨?_, ?_⟩
    · ext c₂; simp only [goodCells, badCells, Finset.mem_union, Finset.mem_filter]
      by_cases h : isGoodOsc2Cell hn M_dir R_disk R_strip v₀ c₂ <;> simp [h]
    · rw [Finset.disjoint_left]; intro c₂ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSplitLHS :
      (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey,
        egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) =
      (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey,
        egloScaleB n m * ∑ ij ∈ bdySqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) +
      (∑ c₂ ∈ goodCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) +
      (∑ c₂ ∈ badCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) := by
    have hPerC : ∀ c₂ ∈ A_act,
        (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) =
        (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ bdySqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) +
        (egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) := by
      intro c₂ _
      have hU := hSplitSq c₂
      simp_rw [hU.1, Finset.sum_union hU.2, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hSum2 : (∑ c₂ ∈ A_act, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) =
        (∑ c₂ ∈ goodCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) +
        (∑ c₂ ∈ badCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) := by
      conv_lhs => rw [hPartAct.1]
      exact Finset.sum_union hPartAct.2
    rw [Finset.sum_congr rfl hPerC, Finset.sum_add_distrib, hSum2]; ring
  -- Part 1: Boundary squares (`bdySqOf c₂`) for ALL `c₂ ∈ A_act`!
  have hPartBdy :
      (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey,
        egloScaleB n m * ∑ ij ∈ bdySqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
      egloScaleB n m * E_bdy_raw +
      (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) * egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
    have hBTripNN : ∀ (c₂ : PaperRefinedCell R0) (K₁ : FixedMacroKey),
        0 ≤ egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := fun c₂ K₁ =>
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hT2NN : ∀ (c₂ : PaperRefinedCell R0) (K₁ : FixedMacroKey) (ij : Fin m × Fin m),
        0 ≤ egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ := fun c₂ K₁ ij => by
      unfold egloT2Macro; dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hStep1 :
        (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey,
          egloScaleB n m * ∑ ij ∈ bdySqOf c₂,
            |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
        egloScaleB n m * (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
            egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) +
        (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) *
          (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃) := by
      have hPerC : ∀ c₂ ∈ A_act,
          (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ bdySqOf c₂,
            |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
          egloScaleB n m * (∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
              egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) +
          (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) *
            (∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃) := by
        intro c₂ hc₂
        have hN2Ge := hN2Min c₂ hc₂
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun K₁ _ => ?_
        have hEach : ∀ ij ∈ bdySqOf c₂,
            |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)| ≤
            egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
            egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := fun ij _ => by
          have := abs_sub (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃)
            (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))
          rw [abs_of_nonneg (hT2NN c₂ K₁ ij), abs_of_nonneg (div_nonneg (hBTripNN c₂ K₁) (Nat.cast_nonneg _))] at this
          exact this
        have hSum := Finset.sum_le_sum hEach
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
        have hMul := mul_le_mul_of_nonneg_left hSum hScPos.le
        rw [mul_add] at hMul
        have hTerm2 : egloScaleB n m * (((bdySqOf c₂).card : ℝ) *
              (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))) ≤
            (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) * egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
          have hDivLe : ((bdySqOf c₂).card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) ≤
              ((K_bdy : ℝ) * (m : ℝ)) / N2_min :=
            div_le_div₀ (by positivity) (hBdyCard c₂) hN2MinPos hN2Ge
          calc egloScaleB n m * (((bdySqOf c₂).card : ℝ) *
                  (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)))
              = egloScaleB n m * (((bdySqOf c₂).card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
                  egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by ring
            _ ≤ egloScaleB n m * (((K_bdy : ℝ) * (m : ℝ)) / N2_min) *
                  egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivLe hScPos.le) (hBTripNN c₂ K₁)
            _ = (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) *
                  egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by ring
        linarith
      calc _ ≤ ∑ c₂ ∈ A_act, (egloScaleB n m * (∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
              egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) +
            (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min) *
              (∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃)) := Finset.sum_le_sum hPerC
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    -- Bound total `∑ c₂ ∈ A_act, ∑ K₁, egloBTripMacro K₁ c₂ B₃ ≤ egloScaleB * (12 * n² * (1 + ln n))`!
    have hBTripTot : (∑ c₂ ∈ A_act, ∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃) ≤
        egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
      simp_rw [sum_egloBTripMacro_fixedMacro_eq]
      rw [Finset.sum_comm]
      calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
              ∑ c₂ ∈ A_act, (band3CollinearPairs RB2 v Finset.univ (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
          ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hBi := band3CollinearPairs_biUnion RB2 v
              ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
              A_act (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) (fun a _ b _ hNe => paperRefinedCellPts_disjoint hn R0 M_dir hNe)
            rw [Finset.singleton_biUnion] at hBi; simp only [Finset.sum_singleton] at hBi
            rw [← hBi]
            have hMono : (band3CollinearPairs RB2 v Finset.univ (A_act.biUnion fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
                (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
                (Finset.product_subset_product Finset.Subset.rfl (Finset.subset_univ _)))
            have hUnivEq : (Finset.univ : Finset (Fin n × Fin n)) =
                Finset.univ.filter fun pt : Fin n × Fin n => 0 ≤ pt.1.1 ∧ pt.1.1 < 0 + n ∧ 0 ≤ pt.2.1 ∧ pt.2.1 < 0 + n := by
              ext pt; simp [pt.1.2, pt.2.2]
            have hBoxU := band3CollinearPairs_box_univ_le hn2 hRB2 hn 0 0 v
            rw [← hUnivEq] at hBoxU
            have hDivLe : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le (by exact_mod_cast hRB2)
            have hSqLe : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
              have h1 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
                sq_le_sq' (by linarith [div_nonneg hnPos.le (Nat.cast_nonneg (α := ℝ) RB2)]) hDivLe
              nlinarith [sq_nonneg (n : ℝ)]
            linarith
        _ = ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (microSubCellPts_card_le_egloScaleB hn R0 M_dir hm B₃) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hBdySumAll hScPos.le
    have h2 := mul_le_mul_of_nonneg_left hBTripTot (by positivity : 0 ≤ egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / N2_min)
    linarith
  -- Part 2: Good cells (`goodCells`) via `osc2_goodCell_int_sum_le`!
  have hPartGood :
      (∑ c₂ ∈ goodCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
        |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
         egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
      2 * egloScaleB n m * E_bdy_raw +
      4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) * E_good_pt +
      2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
        ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
    have hSumEach :
        (∑ c₂ ∈ goodCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
        ∑ c₂ ∈ goodCells,
          (4 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
              ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * E_good_pt +
           2 * egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
              egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ +
           2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
              ((bdySqOf c₂).card : ℝ) * egloScaleB n m * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) :=
      Finset.sum_le_sum fun c₂ hc₂ =>
        osc2_goodCell_int_sum_le hn2 hR0 hM hRB2 hm h3m hK1 hKn hRstrip hDiam hSep hDiskRB
          B₃ v₀ hv₀ c₂ (Finset.mem_filter.mp hc₂).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hSumEach
    have hB3Le := microSubCellPts_card_le_egloScaleB hn R0 M_dir hm B₃
    have hSumCardN2 : (∑ c₂ ∈ goodCells, ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have hDisj : (goodCells : Set (PaperRefinedCell R0)).PairwiseDisjoint (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) :=
        fun a _ b _ hNe => paperRefinedCellPts_disjoint hn R0 M_dir hNe
      have hNat : (∑ c₂ ∈ goodCells, (paperRefinedCellPts hn R0 M_dir c₂).card) ≤ n * n := by
        rw [← Finset.card_biUnion hDisj]
        calc (goodCells.biUnion fun c₂ => paperRefinedCellPts hn R0 M_dir c₂).card
            ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n * n := by simp
      rw [← Nat.cast_sum, sq]; exact_mod_cast hNat
    have hG1 : (∑ c₂ ∈ goodCells, 4 * (Fintype.card FixedMacroKey : ℝ) *
          ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * E_good_pt) ≤
        4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) * E_good_pt := by
      have hFact : (∑ c₂ ∈ goodCells, 4 * (Fintype.card FixedMacroKey : ℝ) *
            ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * E_good_pt) =
          (4 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * E_good_pt) *
            (∑ c₂ ∈ goodCells, ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ => by ring
      rw [hFact]
      calc _ ≤ (4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * E_good_pt) * ((n : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB3Le (by positivity)) hEgoodNN)
              hSumCardN2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = 4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) * E_good_pt := by ring
    have hG2 : (∑ c₂ ∈ goodCells, 2 * egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
          egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤ 2 * egloScaleB n m * E_bdy_raw := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hSub : goodCells ⊆ A_act := Finset.filter_subset _ _
      have hT2NN : ∀ (c₂ : PaperRefinedCell R0) (K₁ : FixedMacroKey) (ij : Fin m × Fin m),
          0 ≤ egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ := fun c₂ K₁ ij => by
        unfold egloT2Macro; dsimp only; split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun c₂ _ _ =>
        Finset.sum_nonneg fun K₁ _ => Finset.sum_nonneg fun ij _ => hT2NN c₂ K₁ ij) hBdySumAll
    have hG3 : (∑ c₂ ∈ goodCells, 2 * (Fintype.card FixedMacroKey : ℝ) *
          ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * ((bdySqOf c₂).card : ℝ) * egloScaleB n m *
          ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) ≤
        2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
          ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := by
      have hCardGood : (goodCells.card : ℝ) ≤ (K_ref : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) hActSub)
      have hEach : ∀ c₂ ∈ goodCells,
          2 * (Fintype.card FixedMacroKey : ℝ) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
            ((bdySqOf c₂).card : ℝ) * egloScaleB n m * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) ≤
          2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
            ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) := fun c₂ _ => by
        have h1 : ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * ((bdySqOf c₂).card : ℝ) ≤
            egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) :=
          mul_le_mul hB3Le (hBdyCard c₂) (Nat.cast_nonneg _) hScPos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card FixedMacroKey : ℝ))
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ egloScaleB n m * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))))
        linarith
      calc ∑ c₂ ∈ goodCells, _ ≤ ∑ _c₂ ∈ goodCells, _ := Finset.sum_le_sum hEach
        _ = (goodCells.card : ℝ) * (2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m *
              ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_ref : ℝ) * (2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m *
              ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m * ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right hCardGood (by positivity)
        _ = _ := by ring
    linarith
  -- Part 3: Bad cells (`badCells`) on `intSqOf c₂`: BOTH terms cancel `N₂` -> `4 * egloScaleB * E_bad_pt`!
  have hPartBad :
      (∑ c₂ ∈ badCells, egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
        |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
         egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)|) ≤
      4 * egloScaleB n m * E_bad_pt := by
    have hPerBad : ∀ c₂ ∈ badCells,
        egloScaleB n m * ∑ K₁ : FixedMacroKey, ∑ ij ∈ intSqOf c₂,
          |egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)| ≤
        4 * ∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
      intro c₂ hc₂
      have hSc2 := egloScaleB_le_two_mul_sq_div hm h3m
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
        lt_of_lt_of_le hN2MinPos (hN2Min c₂ (Finset.mem_filter.mp hc₂).1)
      have hIntEq : ∀ ij ∈ intSqOf c₂, microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = microSquarePts hn hm ij.1 ij.2 :=
        fun ij hij => microSubCellPts_eq_square_of_subset hn hm c₂ ij.1 ij.2 (Finset.mem_filter.mp hij).2
      have hIntCardGe : ∀ ij ∈ intSqOf c₂, ((n / m : ℕ) : ℝ) ^ 2 ≤ ((microSquarePts hn hm ij.1 ij.2).card : ℝ) := by
        intro ij _; have hR := microSquarePts_eq_rect hn hm ij.1 ij.2
        have h1 : (n / m) * (n / m) ≤ (microSquarePts hn hm ij.1 ij.2).card := by
          rw [hR.2.2.2.2.2.2.2]; exact Nat.mul_le_mul hR.2.2.1 hR.2.2.2.2.1
        rw [sq]; exact_mod_cast h1
      have hScaleInt : egloScaleB n m * ((intSqOf c₂).card : ℝ) ≤ 2 * ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
        have hDisj : ((intSqOf c₂ : Finset _) : Set (Fin m × Fin m)).PairwiseDisjoint
            (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hNe =>
          microSubCellPts_disjoint hn R0 M_dir hm fun hEq =>
            hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
        have hSumLe : (∑ ij ∈ intSqOf c₂, ((microSquarePts hn hm ij.1 ij.2).card : ℝ)) ≤
            ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
          have hSub : (intSqOf c₂).biUnion (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ⊆
              paperRefinedCellPts hn R0 M_dir c₂ := by
            intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨ij, _, hwI⟩
            exact ((mem_microSubCellPts_iff hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ w).mp hwI).1
          have hNat : (∑ ij ∈ intSqOf c₂, (microSquarePts hn hm ij.1 ij.2).card) ≤ (paperRefinedCellPts hn R0 M_dir c₂).card := by
            calc ∑ ij ∈ intSqOf c₂, (microSquarePts hn hm ij.1 ij.2).card
                = ∑ ij ∈ intSqOf c₂, (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card :=
                  Finset.sum_congr rfl fun ij hij => by rw [hIntEq ij hij]
              _ = ((intSqOf c₂).biUnion fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card :=
                  (Finset.card_biUnion hDisj).symm
              _ ≤ (paperRefinedCellPts hn R0 M_dir c₂).card := Finset.card_le_card hSub
          rw [← Nat.cast_sum]; exact_mod_cast hNat
        calc egloScaleB n m * ((intSqOf c₂).card : ℝ)
            = ∑ _ij ∈ intSqOf c₂, egloScaleB n m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ ij ∈ intSqOf c₂, 2 * ((microSquarePts hn hm ij.1 ij.2).card : ℝ) :=
              Finset.sum_le_sum fun ij hij => le_trans hSc2 (mul_le_mul_of_nonneg_left (hIntCardGe ij hij) zero_le_two)
          _ = 2 * ∑ ij ∈ intSqOf c₂, ((microSquarePts hn hm ij.1 ij.2).card : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := mul_le_mul_of_nonneg_left hSumLe zero_le_two
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun K₁ _ => ?_
      have hBTripNN : 0 ≤ egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hT2NN : ∀ ij : Fin m × Fin m, 0 ≤ egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ := fun ij => by
        unfold egloT2Macro; dsimp only; split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hTri := Finset.sum_le_sum fun ij (_ : ij ∈ intSqOf c₂) => by
        have := abs_sub (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃)
          (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))
        rw [abs_of_nonneg (hT2NN ij), abs_of_nonneg (div_nonneg hBTripNN hN2Pos.le)] at this; exact this
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hTri
      have hPart1 : egloScaleB n m * ∑ ij ∈ intSqOf c₂, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤
          2 * egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
        rw [Finset.mul_sum]
        have hEach : ∀ ij ∈ intSqOf c₂,
            egloScaleB n m * egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤
            2 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) := by
          intro ij hij
          have hCPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            rw [hIntEq ij hij]; exact lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hNmPos)) (hIntCardGe ij hij)
          have hT2Eq : egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ =
              (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) /
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            unfold egloT2Macro; rw [if_neg hCPos.ne']
          rw [hT2Eq]
          have hScLe : egloScaleB n m ≤ 2 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            rw [hIntEq ij hij]; exact le_trans hSc2 (mul_le_mul_of_nonneg_left (hIntCardGe ij hij) zero_le_two)
          have hDivLe : egloScaleB n m / ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) ≤ 2 :=
            (div_le_iff₀ hCPos).mpr hScLe
          have hSumNN : 0 ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          calc egloScaleB n m * (_ / _) = (egloScaleB n m / _) * _ := by ring
            _ ≤ 2 * _ := mul_le_mul_of_nonneg_right hDivLe hSumNN
        calc ∑ ij ∈ intSqOf c₂, _ ≤ ∑ ij ∈ intSqOf c₂, 2 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) :=
              Finset.sum_le_sum hEach
          _ = 2 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ ij ∈ intSqOf c₂,
                (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ 2 * egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) zero_le_two
              have hDisj : ((intSqOf c₂ : Finset _) : Set (Fin m × Fin m)).PairwiseDisjoint
                  (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hNe =>
                microSubCellPts_disjoint hn R0 M_dir hm fun hEq =>
                  hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
              have hBi := band3CollinearPairs_biUnion RB2 v
                ({0} : Finset (Fin 1)) (fun _ => fixedMacroCellPts hn K₁) (by simp)
                (intSqOf c₂) (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) hDisj
              rw [Finset.singleton_biUnion] at hBi; simp only [Finset.sum_singleton] at hBi
              rw [← hBi]
              have hSub : (intSqOf c₂).biUnion (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ⊆
                  paperRefinedCellPts hn R0 M_dir c₂ := by
                intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨ij, _, hwI⟩
                exact ((mem_microSubCellPts_iff hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ w).mp hwI).1
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
                (Finset.product_subset_product Finset.Subset.rfl hSub))
      have hPart2 : egloScaleB n m * (((intSqOf c₂).card : ℝ) *
            (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))) ≤
          2 * egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
        calc _ = (egloScaleB n m * ((intSqOf c₂).card : ℝ)) *
                (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) := by ring
          _ ≤ (2 * ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
                (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) :=
              mul_le_mul_of_nonneg_right hScaleInt (div_nonneg hBTripNN hN2Pos.le)
          _ = 2 * egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
              calc (2 * ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
                    (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))
                  = 2 * (((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) *
                    (egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))) := by ring
                _ = 2 * egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by rw [mul_div_cancel₀ _ hN2Pos.ne']
      have hMul := mul_le_mul_of_nonneg_left hTri hScPos.le
      rw [mul_add] at hMul; linarith
    calc ∑ c₂ ∈ badCells, _ ≤ ∑ c₂ ∈ badCells, 4 * ∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ :=
          Finset.sum_le_sum hPerBad
      _ = 4 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            ∑ c₂ ∈ badCells, (band3CollinearPairs RB2 v Finset.univ (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
          rw [← Finset.mul_sum]; refine congrArg (4 * ·) ?_
          rw [Finset.sum_congr rfl fun c₂ _ => sum_egloBTripMacro_fixedMacro_eq hn R0 M_dir RB2 hm c₂ B₃, Finset.sum_comm]
      _ ≤ 4 * ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, E_bad_pt := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by norm_num)
          have hDisj : (badCells : Set (PaperRefinedCell R0)).PairwiseDisjoint (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) :=
            fun a _ b _ hNe => paperRefinedCellPts_disjoint hn R0 M_dir hNe
          have hBi := band3CollinearPairs_biUnion RB2 v
            ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
            badCells (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) hDisj
          rw [Finset.singleton_biUnion] at hBi; simp only [Finset.sum_singleton] at hBi
          rw [← hBi]
          have hvClose : rInfVec ((v.1.1 : ℤ) - (v₀.1.1 : ℤ), (v.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ n / m := by
            have hD := microSubCellPts_coord_diff_le hn R0 M_dir hm B₃ hv hv₀
            unfold rInfVec
            exact max_le (by have := abs_le.mp hD.1; omega) (by have := abs_le.mp hD.2; omega)
          have hBadAll : ∀ w ∈ badCells.biUnion (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂),
              rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ 2 * R_disk ∨
              ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ 2 * R_strip ∨
              ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ 2 * R_strip ∨
              (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 2 * (2 * R_strip) ∨
              (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 2 * (2 * R_strip) := by
            intro w hw
            rcases Finset.mem_biUnion.mp hw with ⟨c₂, hc₂, hwc₂⟩
            simpa only [show 2 * (2 * R_strip) = 4 * R_strip by ring] using
              mem_badRegion_of_not_isGoodOsc2Cell hn hR0 hM (by omega) (by omega) v₀ c₂ (Finset.mem_filter.mp hc₂).2 hwc₂
          have hBadLe := osc2_badRegion_sum_le (R_disk := 2 * R_disk) (R_strip := 2 * R_strip) (D_v := n / m)
            hn2 hRB2 (by omega) (by omega) v₀ v hvClose
            (badCells.biUnion fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) hBadAll
          simpa only [show 2 * (2 * R_disk) + 1 = 4 * R_disk + 1 by ring,
            show 2 * (2 * R_strip) = 4 * R_strip by ring,
            show (2 * R_disk) / 2 = R_disk by omega] using hBadLe
      _ = 4 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * E_bad_pt := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * egloScaleB n m * E_bad_pt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (microSubCellPts_card_le_egloScaleB hn R0 M_dir hm B₃) (by norm_num)) hEbadNN
  linarith

set_option maxHeartbeats 1600000 in
private lemma osc2_asymptotic_combine
    {n m M_dir RB2 K R_bdy R_disk R_strip D_ang K_bdy K_ref : ℕ}
    {eta1 α a_min ε_osc C_pre C_ang C_rem_base : ℝ}
    (hn100 : 100 ≤ n) (hm : 0 < m) (h3m : 3 * m ≤ n)
    (hDang16 : 16 ≤ D_ang) (hMdir : 16 * D_ang ^ 7 ≤ M_dir)
    (hRstripPos : 1 ≤ R_strip) (hRdiskPosNat : 0 < R_disk)
    (hEtaPos : 0 < eta1) (hEtaLt : eta1 < 1 / 7) (hαEq : α = eta1 / 18)
    (haMinPos : 0 < a_min) (hεOsc : 0 < ε_osc) (hCprePos : 0 < C_pre)
    (hCangEq : C_ang = C_pre * 2 * (3000 + 600 * (Fintype.card FixedMacroKey : ℝ)))
    (hCremEq : C_rem_base =
      3 * (K_ref : ℝ) * (40000 + 600 * (K_bdy : ℝ)) +
      (96 * (K_bdy : ℝ) / a_min) +
      (64 + 60000 * ((D_ang : ℝ) ^ 3)) +
      4 * (Fintype.card FixedMacroKey : ℝ) *
        (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) +
      64 * (Fintype.card FixedMacroKey : ℝ) * (K_ref : ℝ) * (K_bdy : ℝ) * (D_ang : ℝ))
    (hGeK : (16 : ℝ) ≤ (n : ℝ) ^ (eta1 / 6))
    (hGeRB : (16 : ℝ) ≤ (n : ℝ) ^ eta1)
    (hGeDec : (8 * C_pre * (C_rem_base + 1) * (1 + 1 / α)) / ε_osc + 2 ≤ (n : ℝ) ^ α)
    (hGeLog : 4 * C_pre * (4 * (Fintype.card FixedMacroKey : ℝ) * 10 + 1) / ε_osc + 2 ≤ Real.log (n : ℝ))
    (hAngSmall : C_ang / (D_ang : ℝ) ≤ ε_osc / 2)
    (hNGe64D2 : 64 * ((D_ang : ℝ) ^ 2) + 64 ≤ (n : ℝ))
    (hmBounds : (n : ℝ) ^ (eta1 / 3) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (eta1 / 3))
    (hRB2Bounds : (1 / 2 : ℝ) * (n : ℝ) ^ eta1 ≤ (RB2 : ℝ) ∧ (RB2 : ℝ) ≤ (n : ℝ) ^ eta1 ∧ 1 ≤ RB2)
    (hRbdyBounds : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (2 / 9 : ℝ) * eta1) ≤ (R_bdy : ℝ) ∧
        (R_bdy : ℝ) ≤ (n : ℝ) ^ (1 - (2 / 9 : ℝ) * eta1) ∧ 1 ≤ R_bdy)
    (hKBounds : (1 / 2 : ℝ) * (n : ℝ) ^ (eta1 / 6) ≤ (K : ℝ) ∧ (K : ℝ) ≤ (n : ℝ) ^ (eta1 / 6) ∧ 1 ≤ K ∧ K ≤ n)
    (hRdiskBounds : (n : ℝ) / (2 * (D_ang : ℝ)) ≤ (R_disk : ℝ) ∧ (R_disk : ℝ) ≤ (n : ℝ) / (D_ang : ℝ))
    (hRstripBounds : (n : ℝ) / (2 * ((D_ang : ℝ) ^ 2)) ≤ (R_strip : ℝ) ∧ (R_strip : ℝ) ≤ (n : ℝ) / ((D_ang : ℝ) ^ 2)) :
    let E_mob : ℝ :=
      (((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)) * (1 + Real.log (n : ℝ)) +
      (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) +
      (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
      ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2)
    let δ_C : ℝ :=
      (2 * (n : ℝ) / (R_disk : ℝ)) *
        (32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2))) +
      4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2)
    3 * egloScaleB n m *
      ((K_ref : ℝ) *
        (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 *
          (8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
         (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) *
          (((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))) +
    (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2))) * egloScaleB n m *
      (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) +
    4 * egloScaleB n m *
      ((8 * (n : ℝ) * ((4 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
       (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) *
         ((2 * (n : ℝ) / (R_disk : ℝ)) *
           (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
            2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))) +
    4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) *
      (5 + δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) +
       (2 * (n : ℝ) / (R_disk : ℝ)) *
         (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))) +
    2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
      ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) ≤
    (ε_osc / C_pre) * egloScaleB n m * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  intro E_mob δ_C
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hDangPos : (0 : ℝ) < (D_ang : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαPos : 0 < α := by linarith
  have hLogGe1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    linarith [Real.exp_one_lt_three, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 3 ≤ n)]
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hOneAddLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hLogLePow : Real.log (n : ℝ) ≤ (n : ℝ) ^ α / α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos α)
    rw [Real.log_rpow hnPos] at h1
    exact (le_div_iff₀' hαPos).mpr (by linarith)
  have hPow2Alpha : ∀ {β : ℝ}, 2 * α ≤ β → (n : ℝ) ^ (-β) * (1 + Real.log (n : ℝ)) ≤ (1 + 1 / α) * (n : ℝ) ^ (-α) := by
    intro β hβ
    have h2 : 1 + Real.log (n : ℝ) ≤ (1 + 1 / α) * (n : ℝ) ^ α := by
      have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hαPos.le
      nlinarith [show (1 / α) * (n : ℝ) ^ α = (n : ℝ) ^ α / α by ring]
    calc (n : ℝ) ^ (-β) * (1 + Real.log (n : ℝ))
        ≤ (n : ℝ) ^ (-β) * ((1 + 1 / α) * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hnPos.le _)
      _ = (1 + 1 / α) * ((n : ℝ) ^ (-β) * (n : ℝ) ^ α) := by ring
      _ = (1 + 1 / α) * (n : ℝ) ^ (α - β) := by rw [← Real.rpow_add hnPos]; congr 2; ring
      _ ≤ (1 + 1 / α) * (n : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
  have hNegAlphaSmall : C_pre * (C_rem_base + 1) * (1 + 1 / α) * (n : ℝ) ^ (-α) ≤ ε_osc / 8 := by
    rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hnPos α)]
    have h1 := (div_le_iff₀ hεOsc).mp (show (8 * C_pre * (C_rem_base + 1) * (1 + 1 / α)) / ε_osc ≤ (n : ℝ) ^ α by linarith)
    linarith
  have hInvN_m : ((n / m + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) / (m : ℝ) := by
    have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast (by omega : m ≤ n))
    push_cast; linarith only [h1, h2, show 3 * (n : ℝ) / (m : ℝ) = 3 * ((n : ℝ) / (m : ℝ)) by ring]
  have hInvN_m1 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
    have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast (by omega : m ≤ n))
    push_cast; linarith only [h1, h2, show 2 * (n : ℝ) / (m : ℝ) = 2 * ((n : ℝ) / (m : ℝ)) by ring]
  have hNmLo : (n : ℝ) / (2 * (m : ℝ)) ≤ ((n / m : ℕ) : ℝ) := by
    have h1 : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
      have hd : m * (n / m) + n % m = n := Nat.div_add_mod n m
      have hr : n % m < m := Nat.mod_lt n hm
      have hMul : (n / m + 1) * m = m * (n / m) + m := by ring
      have hNat : n < (n / m + 1) * m := by omega
      exact_mod_cast hNat
    have h2 : (3 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3m
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hNDivRB2 : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta1) := by
    calc (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ eta1) :=
          div_le_div_of_nonneg_left hnPos.le (by positivity) hRB2Bounds.1
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ eta1) := by rw [Real.rpow_one]; ring
      _ = 2 * (n : ℝ) ^ (1 - eta1) := by rw [← Real.rpow_sub hnPos]
  have hNDivM : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (1 - eta1 / 3) := by
    calc (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ (eta1 / 3) :=
          div_le_div_of_nonneg_left hnPos.le (Real.rpow_pos_of_pos hnPos _) hmBounds.1
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (eta1 / 3) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 - eta1 / 3) := (Real.rpow_sub hnPos _ _).symm
  have hInvM : (1 : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (-(eta1 / 3)) := by
    rw [Real.rpow_neg hnPos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hnPos _) hmBounds.1
  have hInvRB2 : (1 : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-eta1) := by
    calc (1 : ℝ) / (RB2 : ℝ) ≤ 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ eta1) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hRB2Bounds.1
      _ = 2 * ((n : ℝ) ^ eta1)⁻¹ := by ring
      _ = 2 * (n : ℝ) ^ (-eta1) := by rw [Real.rpow_neg hnPos.le]
  -- Bound Term A
  have hTermA :
      (K_ref : ℝ) *
        (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 *
          (8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
         (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) *
          (((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) ≤
      (K_ref : ℝ) * (40000 + 600 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
    have hMRDiv : (((m * R_bdy) / n : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (eta1 / 9) := by
      have h1 : (((m * R_bdy) / n : ℕ) : ℝ) ≤ ((m : ℝ) * (R_bdy : ℝ)) / (n : ℝ) := by
        have := Nat.cast_div_le (α := ℝ) (m := m * R_bdy) (n := n); simpa only [Nat.cast_mul] using this
      have h2 : (m : ℝ) * (R_bdy : ℝ) ≤ 2 * (n : ℝ) ^ (1 + eta1 / 9) := by
        calc (m : ℝ) * (R_bdy : ℝ)
            ≤ (2 * (n : ℝ) ^ (eta1 / 3)) * (n : ℝ) ^ (1 - (2 / 9 : ℝ) * eta1) :=
              mul_le_mul hmBounds.2 hRbdyBounds.2.1 (Nat.cast_nonneg _) (by positivity)
          _ = 2 * ((n : ℝ) ^ (eta1 / 3) * (n : ℝ) ^ (1 - (2 / 9 : ℝ) * eta1)) := by ring
          _ = 2 * (n : ℝ) ^ (1 + eta1 / 9) := by rw [← Real.rpow_add hnPos]; congr 2; ring
      calc (((m * R_bdy) / n : ℕ) : ℝ) ≤ (2 * (n : ℝ) ^ (1 + eta1 / 9)) / (n : ℝ) :=
            le_trans h1 (div_le_div_of_nonneg_right h2 hnPos.le)
        _ = 2 * ((n : ℝ) ^ (1 + eta1 / 9) / (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * (n : ℝ) ^ (eta1 / 9) := by rw [← Real.rpow_sub hnPos]; congr 2; ring
    have hNearFac : ((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 ≤ 200 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1) := by
      have h1 : ((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ≤ 13 * (n : ℝ) ^ (eta1 / 9) := by
        have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta1 / 9) := Real.one_le_rpow hn1 (by positivity)
        push_cast; linarith
      calc _ ≤ (13 * (n : ℝ) ^ (eta1 / 9)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 169 * ((n : ℝ) ^ (eta1 / 9)) ^ 2 := by ring
        _ = 169 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 2; ring
        _ ≤ 200 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1) := by nlinarith [Real.rpow_nonneg hnPos.le ((2 / 9 : ℝ) * eta1)]
    have hNearIn : 8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤
        40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta1 / 3)) := by
      have h1 : 8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) ≤
          24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta1 / 3)) := by
        calc _ ≤ 8 * (n : ℝ) * (3 * (n : ℝ) / (m : ℝ)) * (1 + Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvN_m (by positivity)) (by linarith)
          _ = 24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (1 / (m : ℝ)) := by ring
          _ ≤ 24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta1 / 3)) :=
              mul_le_mul_of_nonneg_left hInvM (by positivity)
      have h2 : 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 16 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta1 / 3)) := by
        have hSq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(2 * eta1)) := by
          calc ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (2 * (n : ℝ) ^ (1 - eta1)) ^ 2 := pow_le_pow_left₀ (by positivity) hNDivRB2 2
            _ = 4 * ((n : ℝ) ^ (1 - eta1)) ^ 2 := by ring
            _ = 4 * (n : ℝ) ^ (2 - 2 * eta1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 2; ring
            _ = 4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(2 * eta1))) := by rw [← Real.rpow_add hnPos, sub_eq_add_neg]
            _ = 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(2 * eta1)) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        have hExp : (n : ℝ) ^ (-(2 * eta1)) ≤ (n : ℝ) ^ (-(eta1 / 3)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hLog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
        calc 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(2 * eta1)) := by linarith
          _ ≤ 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(eta1 / 3)) := mul_le_mul_of_nonneg_left hExp (by positivity)
          _ ≤ 16 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta1 / 3)) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog1 (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 2))
                (Real.rpow_nonneg hnPos.le (-(eta1 / 3))); linarith
      linarith
    have hNearTot : ((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 *
          (8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
        40000 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
      have hProd := mul_le_mul hNearFac hNearIn (by positivity) (by positivity)
      have hCombine : (n : ℝ) ^ ((2 / 9 : ℝ) * eta1) * (n : ℝ) ^ (-(eta1 / 3)) ≤ (n : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      calc _ ≤ (200 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1)) *
              (40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta1 / 3))) := hProd
        _ = 8000 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ ((2 / 9 : ℝ) * eta1) * (n : ℝ) ^ (-(eta1 / 3))) := by ring
        _ ≤ 8000 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left hCombine (by positivity)
        _ ≤ 40000 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
            have : 0 ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by positivity
            linarith
    have hFarTot : (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) *
          (((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
        600 * (K_bdy : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
      have hNDivRbdy : 2 * (n : ℝ) / (R_bdy : ℝ) ≤ 4 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1) := by
        calc 2 * (n : ℝ) / (R_bdy : ℝ) ≤ (2 * (n : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - (2 / 9 : ℝ) * eta1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hRbdyBounds.1
          _ = 4 * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 - (2 / 9 : ℝ) * eta1)) := by rw [Real.rpow_one]; ring
          _ = 4 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1) := by rw [← Real.rpow_sub hnPos]; congr 2; ring
      have hPre : (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) ≤
          8 * (K_bdy : ℝ) * (n : ℝ) ^ ((5 / 9 : ℝ) * eta1) := by
        calc _ ≤ (K_bdy : ℝ) * (2 * (n : ℝ) ^ (eta1 / 3)) * (4 * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmBounds.2 (Nat.cast_nonneg _)) hNDivRbdy (by positivity) (by positivity)
          _ = 8 * (K_bdy : ℝ) * ((n : ℝ) ^ (eta1 / 3) * (n : ℝ) ^ ((2 / 9 : ℝ) * eta1)) := by ring
          _ = 8 * (K_bdy : ℝ) * (n : ℝ) ^ ((5 / 9 : ℝ) * eta1) := by rw [← Real.rpow_add hnPos]; congr 2; ring
      have hRBLeNm : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta1 / 3) := by
        calc (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta1) := hNDivRB2
          _ ≤ 2 * (n : ℝ) ^ (1 - eta1 / 3) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) zero_le_two
      have hInLe : ((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
            2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤
          25 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(2 / 3 : ℝ) * eta1) := by
        have hSq1 : ((n / m + 2 : ℕ) : ℝ) ^ 2 ≤ 9 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := by
          have h1 : ((n / m + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - eta1 / 3) := by
            have := mul_le_mul_of_nonneg_left hNDivM (by norm_num : (0 : ℝ) ≤ 3)
            linarith only [hInvN_m, this, show 3 * (n : ℝ) / (m : ℝ) = 3 * ((n : ℝ) / (m : ℝ)) by ring]
          calc _ ≤ (3 * (n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = 9 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := by ring
        have hSq2 : 2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) ≤ 12 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := by
          have h1 : ((n / m + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - eta1 / 3) := by
            have := mul_le_mul_of_nonneg_left hNDivM (by norm_num : (0 : ℝ) ≤ 3)
            linarith only [hInvN_m, this, show 3 * (n : ℝ) / (m : ℝ) = 3 * ((n : ℝ) / (m : ℝ)) by ring]
          have hProd := mul_le_mul h1 hRBLeNm (by positivity) (by positivity)
          linarith only [hProd, show 2 * (3 * (n : ℝ) ^ (1 - eta1 / 3) * (2 * (n : ℝ) ^ (1 - eta1 / 3))) =
              12 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 by ring]
        have hSq3 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := by
          calc _ ≤ (2 * (n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := pow_le_pow_left₀ (by positivity) hRBLeNm 2
            _ = 4 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 := by ring
        have hSqEq : ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 = ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(2 / 3 : ℝ) * eta1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le,
              show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
              ← Real.rpow_add hnPos]
          congr 1; ring
        have hLog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogGe1]
        have hS1 : ((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ≤
            9 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 * (1 + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hSq1 (by linarith only [hLog1])
        have hS23 : 16 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 ≤
            16 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 * (1 + Real.log (n : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hLog1
        have hRhsEq : 25 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(2 / 3 : ℝ) * eta1) =
            25 * ((n : ℝ) ^ (1 - eta1 / 3)) ^ 2 * (1 + Real.log (n : ℝ)) := by rw [hSqEq]; ring
        linarith only [hS1, hSq2, hSq3, hS23, hRhsEq]
      have hCombine : (n : ℝ) ^ ((5 / 9 : ℝ) * eta1) * (n : ℝ) ^ (-(2 / 3 : ℝ) * eta1) ≤ (n : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hαEq])
      calc _ ≤ (8 * (K_bdy : ℝ) * (n : ℝ) ^ ((5 / 9 : ℝ) * eta1)) *
              (25 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(2 / 3 : ℝ) * eta1)) :=
            mul_le_mul hPre hInLe (by positivity) (by positivity)
        _ = 200 * (K_bdy : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
              ((n : ℝ) ^ ((5 / 9 : ℝ) * eta1) * (n : ℝ) ^ (-(2 / 3 : ℝ) * eta1)) := by ring
        _ ≤ 200 * (K_bdy : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left hCombine (by positivity)
        _ ≤ 600 * (K_bdy : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
            have hNN : 0 ≤ (K_bdy : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by positivity
            linarith only [hNN]
    have hAdd := add_le_add hNearTot hFarTot
    have hMul := mul_le_mul_of_nonneg_left hAdd (Nat.cast_nonneg K_ref)
    have hEqR : (K_ref : ℝ) * (40000 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) +
        600 * (K_bdy : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α)) =
      (K_ref : ℝ) * (40000 + 600 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by ring
    linarith only [hMul, hEqR]
  -- Bound Term B
  have hTermB :
      (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2))) * egloScaleB n m *
        (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) ≤
      (96 * (K_bdy : ℝ) / a_min) * egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
    have hSc4 := egloScaleB_le_four_mul_sq_div (n := n) hm (by omega)
    have hFrac : egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2)) ≤
        (8 * (K_bdy : ℝ) / a_min) * (n : ℝ) ^ (-α) := by
      have h1 : egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) ≤ 4 * (K_bdy : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by
        have hmNe : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
        calc _ ≤ (4 * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2)) * ((K_bdy : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hSc4 (by positivity)
          _ = 4 * (K_bdy : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by field_simp [hmNe]
      have hInvA : (1 : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (-α) :=
        le_trans hInvM (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      calc egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2))
          ≤ (4 * (K_bdy : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ))) / ((a_min / 2) * ((n : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (8 * (K_bdy : ℝ) / a_min) * (1 / (m : ℝ)) := by field_simp [hnPos.ne', haMinPos.ne', (Nat.cast_pos.mpr hm).ne']; ring
        _ ≤ (8 * (K_bdy : ℝ) / a_min) * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left hInvA (by positivity)
    have hMul := mul_le_mul_of_nonneg_right hFrac (by have := egloScaleB_pos n m; positivity : (0 : ℝ) ≤ egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))))
    linarith only [hMul,
      show (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2))) *
          (egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)))) =
        (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2))) * egloScaleB n m *
          (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) by ring,
      show (8 * (K_bdy : ℝ) / a_min) * (n : ℝ) ^ (-α) *
          (egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)))) =
        (96 * (K_bdy : ℝ) / a_min) * egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) by ring]
  -- Bound Term C
  have hTermC :
      4 * egloScaleB n m *
        ((8 * (n : ℝ) * ((4 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
         (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) *
           ((2 * (n : ℝ) / (R_disk : ℝ)) *
             (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
              2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))) ≤
      egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
        (3000 / (D_ang : ℝ) + (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α)) := by
    have hRdisk1 : ((4 * R_disk + 1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) / (D_ang : ℝ) := by
      have hD1 : (1 : ℝ) ≤ (D_ang : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_ang)
      have h1 : (1 : ℝ) ≤ (n : ℝ) / (D_ang : ℝ) := by
        rw [le_div_iff₀ hDangPos]; nlinarith only [hNGe64D2, hD1]
      push_cast
      linarith only [h1, hRdiskBounds.2, show 5 * (n : ℝ) / (D_ang : ℝ) = 5 * ((n : ℝ) / (D_ang : ℝ)) by ring]
    have hDisk1 : 8 * (n : ℝ) * ((4 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) ≤
        40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / (D_ang : ℝ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRdisk1 (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ))) (by linarith only [hLogGe1] : 0 ≤ 1 + Real.log (n : ℝ))
      linarith only [this, show 8 * (n : ℝ) * (5 * (n : ℝ) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) =
          40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / (D_ang : ℝ) by ring]
    have hRB2Sq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) := by
      calc ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (2 * (n : ℝ) ^ (1 - eta1)) ^ 2 := pow_le_pow_left₀ (by positivity) hNDivRB2 2
        _ = 4 * ((n : ℝ) ^ (1 - eta1)) ^ 2 := by ring
        _ = 4 * (n : ℝ) ^ (2 - 2 * eta1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 2; ring
        _ = 4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(2 * eta1))) := by rw [← Real.rpow_add hnPos, sub_eq_add_neg]
        _ = 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(2 * eta1)) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hαEq])) (by positivity)
    have h4Rst : ((4 * R_strip : ℕ) : ℝ) ≤ 4 * (n : ℝ) / ((D_ang : ℝ) ^ 2) := by
      push_cast; linarith only [hRstripBounds.2, show 4 * (n : ℝ) / ((D_ang : ℝ) ^ 2) = 4 * ((n : ℝ) / ((D_ang : ℝ) ^ 2)) by ring]
    have hInStrip : (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
          2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
        ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (16 / ((D_ang : ℝ) ^ 4) + 20 * (n : ℝ) ^ (-α)) := by
      have h1 : ((4 * R_strip : ℕ) : ℝ) ^ 2 ≤ 16 * ((n : ℝ) ^ 2) / ((D_ang : ℝ) ^ 4) := by
        calc _ ≤ (4 * (n : ℝ) / ((D_ang : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h4Rst 2
          _ = 16 * ((n : ℝ) ^ 2) / ((D_ang : ℝ) ^ 4) := by ring
      have h2 : 2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) ≤ 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) := by
        have h4LeN : ((4 * R_strip : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
          have hD1 : (1 : ℝ) ≤ (D_ang : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_ang)
          have hD2 : (1 : ℝ) ≤ (D_ang : ℝ) ^ 2 := by nlinarith only [hD1]
          exact le_trans h4Rst (div_le_self (by positivity) hD2)
        have hRBLe : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-α) := by
          calc (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta1) := hNDivRB2
            _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-eta1)) := by rw [← Real.rpow_add hnPos, sub_eq_add_neg]
            _ = 2 * (n : ℝ) * (n : ℝ) ^ (-eta1) := by rw [Real.rpow_one]; ring
            _ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-α) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hαEq])) (by positivity)
        have hM := mul_le_mul (mul_le_mul_of_nonneg_left h4LeN zero_le_two) hRBLe (by positivity) (by positivity)
        linarith only [hM, show 2 * (4 * (n : ℝ)) * (2 * (n : ℝ) * (n : ℝ) ^ (-α)) = 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) by ring]
      have hLog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogGe1]
      have hP1 := mul_le_mul_of_nonneg_right h1 (by linarith only [hLog1] : 0 ≤ 1 + Real.log (n : ℝ))
      have hP2 := mul_le_mul_of_nonneg_left hLog1 (by positivity : (0 : ℝ) ≤ 20 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α))
      linarith only [hP1, h2, hRB2Sq, hP2,
        show (16 * ((n : ℝ) ^ 2) / ((D_ang : ℝ) ^ 4)) * (1 + Real.log (n : ℝ)) +
            20 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)) =
          ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (16 / ((D_ang : ℝ) ^ 4) + 20 * (n : ℝ) ^ (-α)) by ring]
    have hTileTight : ((n / (4 * R_strip) + 1 : ℕ) : ℝ) ≤ (9 / 16 : ℝ) * ((D_ang : ℝ) ^ 2) := by
      have h1 : ((n / (4 * R_strip) : ℕ) : ℝ) ≤ (n : ℝ) / (4 * (R_strip : ℝ)) := by
        have := Nat.cast_div_le (α := ℝ) (m := n) (n := 4 * R_strip); simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
      have h2 : (n : ℝ) / (4 * (R_strip : ℝ)) ≤ ((D_ang : ℝ) ^ 2) / 2 := by
        calc (n : ℝ) / (4 * (R_strip : ℝ)) ≤ (n : ℝ) / (4 * ((n : ℝ) / (2 * ((D_ang : ℝ) ^ 2)))) :=
              div_le_div_of_nonneg_left hnPos.le (by positivity) (mul_le_mul_of_nonneg_left hRstripBounds.1 (by norm_num))
          _ = ((D_ang : ℝ) ^ 2) / 2 := by field_simp [hnPos.ne', hDangPos.ne']; ring
      have hD16 : (16 : ℝ) ≤ (D_ang : ℝ) := by exact_mod_cast hDang16
      have hD2 : (16 : ℝ) ≤ (D_ang : ℝ) ^ 2 := by nlinarith only [hD16]
      push_cast; linarith only [h1, h2, hD2]
    have hFacTight : (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) * (2 * (n : ℝ) / (R_disk : ℝ)) ≤ 36 * ((D_ang : ℝ) ^ 3) := by
      have hNDivRd : 2 * (n : ℝ) / (R_disk : ℝ) ≤ 4 * (D_ang : ℝ) := by
        calc 2 * (n : ℝ) / (R_disk : ℝ) ≤ (2 * (n : ℝ)) / ((n : ℝ) / (2 * (D_ang : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hRdiskBounds.1
          _ = 4 * (D_ang : ℝ) := by field_simp [hnPos.ne', hDangPos.ne']; ring
      have hProd := mul_le_mul (mul_le_mul_of_nonneg_left hTileTight (by norm_num : (0 : ℝ) ≤ 16)) hNDivRd (by positivity) (by positivity)
      linarith [show 16 * ((9 / 16 : ℝ) * (D_ang : ℝ) ^ 2) * (4 * (D_ang : ℝ)) = 36 * (D_ang : ℝ) ^ 3 by ring]
    have hStripTight : (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) *
          ((2 * (n : ℝ) / (R_disk : ℝ)) *
            (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
             2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) ≤
        ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (576 / (D_ang : ℝ) + 720 * ((D_ang : ℝ) ^ 3) * (n : ℝ) ^ (-α)) := by
      have hProd := mul_le_mul hFacTight hInStrip (by positivity) (by positivity)
      have hEq : (36 * (D_ang : ℝ) ^ 3) * (((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (16 / (D_ang : ℝ) ^ 4 + 20 * (n : ℝ) ^ (-α))) =
          ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (576 / (D_ang : ℝ) + 720 * ((D_ang : ℝ) ^ 3) * (n : ℝ) ^ (-α)) := by
        field_simp [hDangPos.ne']; ring
      linarith [show (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) * ((2 * (n : ℝ) / (R_disk : ℝ)) * _) =
          ((16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) * (2 * (n : ℝ) / (R_disk : ℝ))) * _ by ring]
    have hLog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogGe1]
    have hInside : (8 * (n : ℝ) * ((4 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
          (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) *
            ((2 * (n : ℝ) / (R_disk : ℝ)) *
              (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
               2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) ≤
        ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
          (616 / (D_ang : ℝ) + (16 + 720 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α)) := by
      have h4RB : 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 16 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
        have h1 : 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) := by linarith only [hRB2Sq]
        have h2 := mul_le_mul_of_nonneg_left hLog1 (by positivity : (0 : ℝ) ≤ 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α))
        linarith only [h1, h2, show 16 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)) =
            16 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) by ring]
      have hEqIn : 40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / (D_ang : ℝ) +
          16 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) +
          ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (576 / (D_ang : ℝ) + 720 * ((D_ang : ℝ) ^ 3) * (n : ℝ) ^ (-α)) =
        ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
          (616 / (D_ang : ℝ) + (16 + 720 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α)) := by ring
      linarith only [hDisk1, h4RB, hStripTight, hEqIn]
    have hMul := mul_le_mul_of_nonneg_left hInside (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (egloScaleB_pos n m).le)
    have hNN1 : 0 ≤ egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / (D_ang : ℝ) := by
      have := egloScaleB_pos n m; positivity
    have hNN2 : 0 ≤ egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * ((D_ang : ℝ) ^ 3) * (n : ℝ) ^ (-α) := by
      have := egloScaleB_pos n m; positivity
    have hEqC1 : 4 * egloScaleB n m * (((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
        (616 / (D_ang : ℝ) + (16 + 720 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α))) =
      2464 * (egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / (D_ang : ℝ)) +
      64 * (egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α)) +
      2880 * (egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * ((D_ang : ℝ) ^ 3) * (n : ℝ) ^ (-α)) := by ring
    have hEqC2 : egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
        (3000 / (D_ang : ℝ) + (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α)) =
      3000 * (egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / (D_ang : ℝ)) +
      64 * (egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α)) +
      60000 * (egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * ((D_ang : ℝ) ^ 3) * (n : ℝ) ^ (-α)) := by ring
    linarith only [hMul, hNN1, hNN2, hEqC1, hEqC2]
  -- Bound Term D (`E_good_pt`)
  have hEmobLe : E_mob ≤ 600 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
    have hDenSq : ((n : ℝ) ^ 2) / (4 * ((m : ℝ) ^ 2)) ≤ ((n / m : ℕ) : ℝ) ^ 2 := by
      calc ((n : ℝ) ^ 2) / (4 * ((m : ℝ) ^ 2)) = ((n : ℝ) / (2 * (m : ℝ))) ^ 2 := by ring
        _ ≤ ((n / m : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hNmLo 2
    have hInvDenSq : 1 / ((n / m : ℕ) : ℝ) ^ 2 ≤ 4 * ((m : ℝ) ^ 2) / ((n : ℝ) ^ 2) := by
      have hPos : (0 : ℝ) < ((n : ℝ) ^ 2) / (4 * ((m : ℝ) ^ 2)) := by positivity
      calc 1 / ((n / m : ℕ) : ℝ) ^ 2 ≤ 1 / (((n : ℝ) ^ 2) / (4 * ((m : ℝ) ^ 2))) :=
            div_le_div_of_nonneg_left zero_le_one hPos hDenSq
        _ = 4 * ((m : ℝ) ^ 2) / ((n : ℝ) ^ 2) := by field_simp [hnPos.ne', (Nat.cast_pos.mpr hm).ne']
    have hM2DivRB : ((m : ℝ) ^ 2) / (RB2 : ℝ) ≤ 8 * (n : ℝ) ^ (-(eta1 / 3)) := by
      have hm2 : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * eta1) := by
        calc (m : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (eta1 / 3)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmBounds.2 2
          _ = 4 * ((n : ℝ) ^ (eta1 / 3)) ^ 2 := by ring
          _ = 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * eta1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 2; ring
      calc ((m : ℝ) ^ 2) / (RB2 : ℝ) = ((m : ℝ) ^ 2) * (1 / (RB2 : ℝ)) := by ring
        _ ≤ (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * eta1)) * (2 * (n : ℝ) ^ (-eta1)) :=
            mul_le_mul hm2 hInvRB2 (by positivity) (by positivity)
        _ = 8 * (n : ℝ) ^ (-(eta1 / 3)) := by
            rw [show 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * eta1) * (2 * (n : ℝ) ^ (-eta1)) =
                8 * ((n : ℝ) ^ ((2 / 3 : ℝ) * eta1) * (n : ℝ) ^ (-eta1)) by ring, ← Real.rpow_add hnPos]
            congr 2; ring
    have hE1 : (((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)) * (1 + Real.log (n : ℝ)) ≤
        256 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
      have hPre : ((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2) ≤
          256 * (n : ℝ) ^ (-(eta1 / 3)) := by
        have hNum : (2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ)) ≤ 8 * ((n : ℝ) ^ 2) / ((RB2 : ℝ) * (m : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInvN_m1 zero_le_two) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ))
          linarith only [h1, show (2 * (n : ℝ) / (RB2 : ℝ)) * (2 * (2 * (n : ℝ) / (m : ℝ))) = 8 * ((n : ℝ) ^ 2) / ((RB2 : ℝ) * (m : ℝ)) by ring]
        calc ((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) / (((n / m : ℕ) : ℝ) ^ 2)
            = ((2 * (n : ℝ) / (RB2 : ℝ)) * (2 * ((n / m + 1 : ℕ) : ℝ))) * (1 / ((n / m : ℕ) : ℝ) ^ 2) := by ring
          _ ≤ (8 * ((n : ℝ) ^ 2) / ((RB2 : ℝ) * (m : ℝ))) * (4 * ((m : ℝ) ^ 2) / ((n : ℝ) ^ 2)) :=
              mul_le_mul hNum hInvDenSq (by positivity) (by positivity)
          _ = 32 * ((m : ℝ) / (RB2 : ℝ)) := by field_simp [hnPos.ne', (Nat.cast_pos.mpr hm).ne', (Nat.cast_pos.mpr hRB2Bounds.2.2).ne']; ring
          _ ≤ 32 * (((m : ℝ) ^ 2) / (RB2 : ℝ)) := by
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith only [hm1]) (Nat.cast_nonneg RB2)) (by norm_num)
          _ ≤ 32 * (8 * (n : ℝ) ^ (-(eta1 / 3))) := mul_le_mul_of_nonneg_left hM2DivRB (by norm_num)
          _ = 256 * (n : ℝ) ^ (-(eta1 / 3)) := by ring
      calc _ ≤ (256 * (n : ℝ) ^ (-(eta1 / 3))) * (1 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hPre (by linarith only [hLogGe1])
        _ = 256 * ((n : ℝ) ^ (-(eta1 / 3)) * (1 + Real.log (n : ℝ))) := by ring
        _ ≤ 256 * ((1 + 1 / α) * (n : ℝ) ^ (-α)) := mul_le_mul_of_nonneg_left (hPow2Alpha (by linarith only [hEtaPos, hαEq])) (by norm_num)
        _ = 256 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by ring
    have hE2 : (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) ≤ 256 * (n : ℝ) ^ (-α) := by
      calc (2 * ((2 * (n : ℝ) / (RB2 : ℝ)) ^ 2) * (K : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2)
          = (8 * ((n : ℝ) ^ 2) * (K : ℝ) / ((RB2 : ℝ) ^ 2)) * (1 / ((n / m : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (8 * ((n : ℝ) ^ 2) * (K : ℝ) / ((RB2 : ℝ) ^ 2)) * (4 * ((m : ℝ) ^ 2) / ((n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hInvDenSq (by positivity)
        _ = 32 * (((m : ℝ) ^ 2) / (RB2 : ℝ)) * ((K : ℝ) / (RB2 : ℝ)) := by
            field_simp [hnPos.ne', (Nat.cast_pos.mpr hRB2Bounds.2.2).ne']; ring
        _ ≤ 32 * (8 * (n : ℝ) ^ (-(eta1 / 3))) * 1 := by
            have hKLeRB : (K : ℝ) / (RB2 : ℝ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr hRB2Bounds.2.2)]
              have h1 : (n : ℝ) ^ (eta1 / 6) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ eta1 := by
                have hRat : (2 : ℝ) ≤ (n : ℝ) ^ ((5 / 6 : ℝ) * eta1) := by
                  have hP := Real.rpow_le_rpow_of_exponent_le hn1 (show eta1 / 6 ≤ (5 / 6 : ℝ) * eta1 by linarith only [hEtaPos])
                  linarith only [hP, hGeK]
                have hMul := mul_le_mul_of_nonneg_left hRat (Real.rpow_nonneg hnPos.le (eta1 / 6))
                rw [← Real.rpow_add hnPos, show eta1 / 6 + (5 / 6 : ℝ) * eta1 = eta1 by ring] at hMul
                linarith only [hMul]
              linarith only [h1, hKBounds.2.1, hRB2Bounds.1]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hM2DivRB (by norm_num)) hKLeRB (by positivity) (by positivity)
        _ = 256 * (n : ℝ) ^ (-(eta1 / 3)) := by ring
        _ ≤ 256 * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hαEq])) (by norm_num)
    have hE3 : (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) ≤ 2 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
      have hInvK : 1 / (K : ℝ) ≤ 2 * (n : ℝ) ^ (-(eta1 / 6)) := by
        calc 1 / (K : ℝ) ≤ 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ (eta1 / 6)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hKBounds.1
          _ = 2 * ((n : ℝ) ^ (eta1 / 6))⁻¹ := by ring
          _ = 2 * (n : ℝ) ^ (-(eta1 / 6)) := by rw [Real.rpow_neg hnPos.le]
      calc (1 / (K : ℝ)) * (1 + Real.log (n : ℝ))
          ≤ (2 * (n : ℝ) ^ (-(eta1 / 6))) * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right hInvK (by linarith only [hLogGe1])
        _ = 2 * ((n : ℝ) ^ (-(eta1 / 6)) * (1 + Real.log (n : ℝ))) := by ring
        _ ≤ 2 * ((1 + 1 / α) * (n : ℝ) ^ (-α)) := mul_le_mul_of_nonneg_left (hPow2Alpha (by linarith only [hEtaPos, hαEq])) zero_le_two
        _ = 2 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by ring
    have hE4 : ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) ≤ 64 * (n : ℝ) ^ (-α) := by
      calc ((2 * (n : ℝ) / (RB2 : ℝ)) * (n : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2)
          = (2 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) * (1 / ((n / m : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (2 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) * (4 * ((m : ℝ) ^ 2) / ((n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hInvDenSq (by positivity)
        _ = 8 * (((m : ℝ) ^ 2) / (RB2 : ℝ)) := by field_simp [hnPos.ne']; ring
        _ ≤ 8 * (8 * (n : ℝ) ^ (-(eta1 / 3))) := mul_le_mul_of_nonneg_left hM2DivRB (by norm_num)
        _ = 64 * (n : ℝ) ^ (-(eta1 / 3)) := by ring
        _ ≤ 64 * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hαEq])) (by norm_num)
    have hA1 : (1 : ℝ) ≤ 1 + 1 / α := by have hPos : 0 < 1 / α := div_pos zero_lt_one hαPos; linarith only [hPos]
    have hPowNN : 0 ≤ (n : ℝ) ^ (-α) := Real.rpow_nonneg hnPos.le _
    have hE2A : 256 * (n : ℝ) ^ (-α) ≤ 256 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (by norm_num : (0 : ℝ) ≤ 256)) hPowNN
      linarith only [this]
    have hE4A : 64 * (n : ℝ) ^ (-α) ≤ 64 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (by norm_num : (0 : ℝ) ≤ 64)) hPowNN
      linarith only [this]
    have hSumNN : 0 ≤ (1 + 1 / α) * (n : ℝ) ^ (-α) := mul_nonneg (by linarith only [hA1]) hPowNN
    dsimp only [E_mob]; linarith only [hE1, hE2, hE2A, hE3, hE4, hE4A, hSumNN]
  have hDeltaCLe : δ_C ≤ 65 / (D_ang : ℝ) := by
    have hNDivRd : (n : ℝ) / (R_disk : ℝ) ≤ 2 * (D_ang : ℝ) := by
      calc (n : ℝ) / (R_disk : ℝ) ≤ (n : ℝ) / ((n : ℝ) / (2 * (D_ang : ℝ))) :=
            div_le_div_of_nonneg_left hnPos.le (by positivity) hRdiskBounds.1
        _ = 2 * (D_ang : ℝ) := by field_simp [hnPos.ne', hDangPos.ne']
    have hNDivRs : (n : ℝ) / (R_strip : ℝ) ≤ 2 * ((D_ang : ℝ) ^ 2) := by
      calc (n : ℝ) / (R_strip : ℝ) ≤ (n : ℝ) / ((n : ℝ) / (2 * ((D_ang : ℝ) ^ 2))) :=
            div_le_div_of_nonneg_left hnPos.le (by positivity) hRstripBounds.1
        _ = 2 * ((D_ang : ℝ) ^ 2) := by field_simp [hnPos.ne', hDangPos.ne']
    have hDivM : ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (16 * ((D_ang : ℝ) ^ 7)) := by
      have h1 : ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (M_dir : ℝ) := Nat.cast_div_le
      have hMGe : 16 * ((D_ang : ℝ) ^ 7) ≤ (M_dir : ℝ) := by exact_mod_cast hMdir
      exact le_trans h1 (div_le_div_of_nonneg_left hnPos.le (by positivity) hMGe)
    have hT1 : (2 * (n : ℝ) / (R_disk : ℝ)) *
          (32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2))) ≤ 64 / (D_ang : ℝ) := by
      have hEq : (2 * (n : ℝ) / (R_disk : ℝ)) *
            (32 * ((n / M_dir : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((R_disk : ℝ) * ((R_strip : ℝ) ^ 2))) =
          64 * (((n / M_dir : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / (R_disk : ℝ)) ^ 2 * ((n : ℝ) / (R_strip : ℝ)) ^ 2 := by
        field_simp [hnPos.ne', (Nat.cast_pos.mpr hRdiskPosNat).ne', (Nat.cast_pos.mpr hRstripPos).ne']; ring
      rw [hEq]
      have h1 : ((n / M_dir : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (16 * ((D_ang : ℝ) ^ 7)) := by
        rw [div_le_iff₀ hnPos]
        calc ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (16 * ((D_ang : ℝ) ^ 7)) := hDivM
          _ = 1 / (16 * ((D_ang : ℝ) ^ 7)) * (n : ℝ) := by ring
      have h2 : ((n : ℝ) / (R_disk : ℝ)) ^ 2 ≤ 4 * ((D_ang : ℝ) ^ 2) := by
        calc _ ≤ (2 * (D_ang : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hNDivRd 2
          _ = 4 * ((D_ang : ℝ) ^ 2) := by ring
      have h3 : ((n : ℝ) / (R_strip : ℝ)) ^ 2 ≤ 4 * ((D_ang : ℝ) ^ 4) := by
        calc _ ≤ (2 * ((D_ang : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hNDivRs 2
          _ = 4 * ((D_ang : ℝ) ^ 4) := by ring
      calc _ ≤ 64 * (1 / (16 * ((D_ang : ℝ) ^ 7))) * (4 * ((D_ang : ℝ) ^ 2)) * (4 * ((D_ang : ℝ) ^ 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity))
              h3 (by positivity) (by positivity)
        _ = 64 / (D_ang : ℝ) := by field_simp [hDangPos.ne']; ring
    have hT2 : 4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2) ≤ 1 / (D_ang : ℝ) := by
      have hEq : 4 * (n : ℝ) * ((n / M_dir : ℕ) : ℝ) / ((R_disk : ℝ) ^ 2) =
          4 * (((n / M_dir : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / (R_disk : ℝ)) ^ 2 := by
        field_simp [hnPos.ne', (Nat.cast_pos.mpr hRdiskPosNat).ne']
      rw [hEq]
      have h1 : ((n / M_dir : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (16 * ((D_ang : ℝ) ^ 7)) := by
        rw [div_le_iff₀ hnPos]
        calc ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (16 * ((D_ang : ℝ) ^ 7)) := hDivM
          _ = 1 / (16 * ((D_ang : ℝ) ^ 7)) * (n : ℝ) := by ring
      have h2 : ((n : ℝ) / (R_disk : ℝ)) ^ 2 ≤ 4 * ((D_ang : ℝ) ^ 2) := by
        calc _ ≤ (2 * (D_ang : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hNDivRd 2
          _ = 4 * ((D_ang : ℝ) ^ 2) := by ring
      have hD5 : (D_ang : ℝ) ≤ (D_ang : ℝ) ^ 5 := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ D_ang)) (by decide)
      calc _ ≤ 4 * (1 / (16 * ((D_ang : ℝ) ^ 7))) * (4 * ((D_ang : ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
        _ = 1 / ((D_ang : ℝ) ^ 5) := by field_simp [hDangPos.ne']; ring
        _ ≤ 1 / (D_ang : ℝ) := div_le_div_of_nonneg_left zero_le_one hDangPos hD5
    dsimp only [δ_C]
    linarith only [hT1, hT2, show 64 / (D_ang : ℝ) + 1 / (D_ang : ℝ) = 65 / (D_ang : ℝ) by ring]
  have hEgoodLe :
      5 + δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) +
        (2 * (n : ℝ) / (R_disk : ℝ)) *
          (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) ≤
      5 + (150 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
        ((1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
    have hNDivRd : 2 * (n : ℝ) / (R_disk : ℝ) ≤ 4 * (D_ang : ℝ) := by
      calc 2 * (n : ℝ) / (R_disk : ℝ) ≤ (2 * (n : ℝ)) / ((n : ℝ) / (2 * (D_ang : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hRdiskBounds.1
        _ = 4 * (D_ang : ℝ) := by field_simp [hnPos.ne', hDangPos.ne']; ring
    have hRBMul : (2 * (n : ℝ) / (R_disk : ℝ)) * (2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) ≤
        20 / (D_ang : ℝ) + 64 * ((D_ang : ℝ) ^ 2) * (n : ℝ) ^ (-α) := by
      have hDivM : ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ) ≤ 1 / (8 * ((D_ang : ℝ) ^ 6)) := by
        have h1 : ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (16 * ((D_ang : ℝ) ^ 7)) := by
          have hMGe : 16 * ((D_ang : ℝ) ^ 7) ≤ (M_dir : ℝ) := by exact_mod_cast hMdir
          exact le_trans Nat.cast_div_le (div_le_div_of_nonneg_left hnPos.le (by positivity) hMGe)
        calc ((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)
            ≤ ((n : ℝ) / (16 * ((D_ang : ℝ) ^ 7))) / ((n : ℝ) / (2 * (D_ang : ℝ))) :=
              div_le_div₀ (by positivity) h1 (by positivity) hRdiskBounds.1
          _ = 1 / (8 * ((D_ang : ℝ) ^ 6)) := by field_simp [hnPos.ne', hDangPos.ne']; ring
      have hSplit : (8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ) =
          8 * (((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)) + 4 * (((RB2 + 1 : ℕ) : ℝ) / (R_disk : ℝ)) := by ring
      rw [hSplit]
      have hD5 : (D_ang : ℝ) ≤ (D_ang : ℝ) ^ 5 := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ D_ang)) (by decide)
      have h8 : 4 * (D_ang : ℝ) * (2 / ((D_ang : ℝ) ^ 6)) ≤ 8 / (D_ang : ℝ) := by
        have hEq : 4 * (D_ang : ℝ) * (2 / ((D_ang : ℝ) ^ 6)) = 8 / ((D_ang : ℝ) ^ 5) := by field_simp [hDangPos.ne']; ring
        rw [hEq]; exact div_le_div_of_nonneg_left (by norm_num) hDangPos hD5
      have hRBDivTight : ((RB2 + 1 : ℕ) : ℝ) / (R_disk : ℝ) ≤ (D_ang : ℝ) * (n : ℝ) ^ (-α) := by
        have hRB : ((RB2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ eta1 := by push_cast; linarith only [hRB2Bounds.2.1, hGeRB]
        have hExtra : (n : ℝ) ^ (eta1 - 1) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (-α) := by
          have h1 : (n : ℝ) ^ (eta1 - 1) * (n : ℝ) ^ eta1 = (n : ℝ) ^ (2 * eta1 - 1) := by
            rw [← Real.rpow_add hnPos]; congr 1; ring
          have h2 : (n : ℝ) ^ (2 * eta1 - 1) ≤ (n : ℝ) ^ (-α) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hαEq])
          have h3 : (16 : ℝ) * (n : ℝ) ^ (eta1 - 1) ≤ (n : ℝ) ^ (eta1 - 1) * (n : ℝ) ^ eta1 := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hGeRB (Real.rpow_nonneg hnPos.le _)
          linarith only [h1, h2, h3]
        calc ((RB2 + 1 : ℕ) : ℝ) / (R_disk : ℝ)
            ≤ (2 * (n : ℝ) ^ eta1) / ((n : ℝ) / (2 * (D_ang : ℝ))) :=
              div_le_div₀ (by positivity) hRB (by positivity) hRdiskBounds.1
          _ = 4 * (D_ang : ℝ) * ((n : ℝ) ^ eta1 / (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one, div_div_eq_mul_div]; ring
          _ = 4 * (D_ang : ℝ) * (n : ℝ) ^ (eta1 - 1) := by rw [← Real.rpow_sub hnPos]
          _ ≤ 4 * (D_ang : ℝ) * ((1 / 16 : ℝ) * (n : ℝ) ^ (-α)) := mul_le_mul_of_nonneg_left hExtra (by positivity)
          _ ≤ (D_ang : ℝ) * (n : ℝ) ^ (-α) := by
              have hNN : 0 ≤ (D_ang : ℝ) * (n : ℝ) ^ (-α) := by positivity
              linarith only [hNN]
      have hInTight : 2 * (8 * (((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)) + 4 * (((RB2 + 1 : ℕ) : ℝ) / (R_disk : ℝ))) ≤
          2 / ((D_ang : ℝ) ^ 6) + 8 * (D_ang : ℝ) * (n : ℝ) ^ (-α) := by
        have h1 : 8 * (((n / M_dir : ℕ) : ℝ) / (R_disk : ℝ)) ≤ 1 / ((D_ang : ℝ) ^ 6) := by
          have hM := mul_le_mul_of_nonneg_left hDivM (by norm_num : (0 : ℝ) ≤ 8)
          linarith only [hM, show 8 * (1 / (8 * (D_ang : ℝ) ^ 6)) = 1 / (D_ang : ℝ) ^ 6 by ring]
        linarith only [h1, hRBDivTight,
          show 2 * (1 / ((D_ang : ℝ) ^ 6) + 4 * ((D_ang : ℝ) * (n : ℝ) ^ (-α))) =
            2 / ((D_ang : ℝ) ^ 6) + 8 * (D_ang : ℝ) * (n : ℝ) ^ (-α) by ring]
      have hProdT := mul_le_mul hNDivRd hInTight (by positivity) (by positivity)
      have hDnn : 0 ≤ (D_ang : ℝ) ^ 2 * (n : ℝ) ^ (-α) := by positivity
      have hDinvNN : 0 ≤ 1 / (D_ang : ℝ) := by positivity
      linarith only [hProdT, h8, hDnn, hDinvNN,
        show 4 * (D_ang : ℝ) * (2 / (D_ang : ℝ) ^ 6 + 8 * (D_ang : ℝ) * (n : ℝ) ^ (-α)) =
          4 * (D_ang : ℝ) * (2 / (D_ang : ℝ) ^ 6) + 32 * (D_ang : ℝ) ^ 2 * (n : ℝ) ^ (-α) by ring,
        show 8 / (D_ang : ℝ) = 8 * (1 / (D_ang : ℝ)) by ring,
        show 20 / (D_ang : ℝ) = 20 * (1 / (D_ang : ℝ)) by ring]
    have hDeltaLe1200 : δ_C ≤ 1200 := by
      have h1 : 65 / (D_ang : ℝ) ≤ 65 := div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ D_ang))
      linarith only [hDeltaCLe, h1]
    have hProd1 : δ_C * (2 * (1 + Real.log (n : ℝ))) ≤ (130 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hDeltaCLe (by linarith only [hLogGe1] : (0 : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)))
      linarith only [h1, show (65 / (D_ang : ℝ)) * (2 * (1 + Real.log (n : ℝ))) = (130 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) by ring]
    have hProd2 : δ_C * E_mob ≤ 1200 * (600 * (1 + 1 / α) * (n : ℝ) ^ (-α)) :=
      mul_le_mul hDeltaLe1200 hEmobLe (by dsimp only [E_mob]; positivity) (by norm_num)
    have hProd3 : (2 * (n : ℝ) / (R_disk : ℝ)) * E_mob ≤ 4 * (D_ang : ℝ) * (600 * (1 + 1 / α) * (n : ℝ) ^ (-α)) :=
      mul_le_mul hNDivRd hEmobLe (by dsimp only [E_mob]; positivity) (by positivity)
    have hLog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogGe1]
    have h20Log : 20 / (D_ang : ℝ) ≤ (20 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hLog1 (by positivity : (0 : ℝ) ≤ 20 / (D_ang : ℝ)); linarith only [h1]
    have hA1 : (1 : ℝ) ≤ 1 + 1 / α := by have hPos : 0 < 1 / α := div_pos zero_lt_one hαPos; linarith only [hPos]
    have h64A : 64 * ((D_ang : ℝ) ^ 2) * (n : ℝ) ^ (-α) ≤ 64 * ((D_ang : ℝ) ^ 2) * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ 64 * (D_ang : ℝ) ^ 2))
        (Real.rpow_nonneg hnPos.le (-α))
      linarith only [h1]
    have hD_E : 4 * (D_ang : ℝ) * (600 * (1 + 1 / α) * (n : ℝ) ^ (-α)) ≤
        1200 * (D_ang : ℝ) * 600 * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
      have hNN : 0 ≤ (D_ang : ℝ) * (1 + 1 / α) * (n : ℝ) ^ (-α) := by positivity
      linarith only [hNN]
    have hExp1 : δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) = δ_C * (2 * (1 + Real.log (n : ℝ))) + δ_C * E_mob := by ring
    have hExp2 : (2 * (n : ℝ) / (R_disk : ℝ)) * (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) =
        (2 * (n : ℝ) / (R_disk : ℝ)) * E_mob + (2 * (n : ℝ) / (R_disk : ℝ)) * (2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ))) := by ring
    have hExpR : (130 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) + (20 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
        1200 * (600 * (1 + 1 / α) * (n : ℝ) ^ (-α)) + 1200 * (D_ang : ℝ) * 600 * (1 + 1 / α) * (n : ℝ) ^ (-α) +
        64 * ((D_ang : ℝ) ^ 2) * (1 + 1 / α) * (n : ℝ) ^ (-α) =
      (150 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
        ((1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α) := by ring
    linarith only [hExp1, hExp2, hExpR, hProd1, hProd2, hProd3, hD_E, hRBMul, h20Log, h64A]
  -- Bound Term E
  have hTermE :
      2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
        ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) ≤
      64 * (Fintype.card FixedMacroKey : ℝ) * (K_ref : ℝ) * (K_bdy : ℝ) * (D_ang : ℝ) *
        egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) := by
    have hSc4 := egloScaleB_le_four_mul_sq_div (n := n) hm (by omega)
    have hMSc : (m : ℝ) * egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) := by
      have hmNe : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      have hInvA : (1 : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (-α) :=
        le_trans hInvM (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hαEq]))
      calc (m : ℝ) * egloScaleB n m ≤ (m : ℝ) * (4 * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hSc4 (Nat.cast_nonneg m)
        _ = 4 * ((n : ℝ) ^ 2) * (1 / (m : ℝ)) := by field_simp [hmNe]
        _ ≤ 4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left hInvA (by positivity)
    have h4Rd : 4 * (n : ℝ) / (R_disk : ℝ) ≤ 8 * (D_ang : ℝ) := by
      calc 4 * (n : ℝ) / (R_disk : ℝ) ≤ (4 * (n : ℝ)) / ((n : ℝ) / (2 * (D_ang : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hRdiskBounds.1
        _ = 8 * (D_ang : ℝ) := by field_simp [hnPos.ne', hDangPos.ne']; ring
    have hProd := mul_le_mul hMSc h4Rd (by positivity) (by positivity)
    have hMul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hProd (by linarith only [hLogGe1] : 0 ≤ 1 + Real.log (n : ℝ)))
      (by have := egloScaleB_pos n m; positivity :
        0 ≤ 2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * (K_bdy : ℝ))
    linarith only [hMul,
      show 2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
        ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) =
      2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * (K_bdy : ℝ) *
        (((m : ℝ) * egloScaleB n m * (4 * (n : ℝ) / (R_disk : ℝ))) * (1 + Real.log (n : ℝ))) by ring,
      show 2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * (K_bdy : ℝ) *
        (((4 * ((n : ℝ) ^ 2) * (n : ℝ) ^ (-α)) * (8 * (D_ang : ℝ))) * (1 + Real.log (n : ℝ))) =
      64 * (Fintype.card FixedMacroKey : ℝ) * (K_ref : ℝ) * (K_bdy : ℝ) * (D_ang : ℝ) *
        egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) by ring]
  -- Combine ALL 5 bounds
  have hA1 : (1 : ℝ) ≤ 1 + 1 / α := by have hPos : 0 < 1 / α := div_pos zero_lt_one hαPos; linarith only [hPos]
  have hLog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogGe1]
  have hConst5 : 4 * (Fintype.card FixedMacroKey : ℝ) * 5 ≤ (ε_osc / (4 * C_pre)) * Real.log (n : ℝ) := by
    have h1 : 4 * C_pre * (4 * (Fintype.card FixedMacroKey : ℝ) * 10 + 1) / ε_osc ≤ Real.log (n : ℝ) := by
      linarith only [hGeLog]
    have h2 := (div_le_iff₀ hεOsc).mp h1
    have h3 : (4 * C_pre) * (4 * (Fintype.card FixedMacroKey : ℝ) * 5) ≤ ε_osc * Real.log (n : ℝ) := by
      have hCardNN : (0 : ℝ) ≤ (Fintype.card FixedMacroKey : ℝ) := Nat.cast_nonneg _
      nlinarith only [h2, hCprePos, hCardNN]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_pre)]; linarith only [h3]
  have hTermA3 := mul_le_mul_of_nonneg_left hTermA (by have := egloScaleB_pos n m; positivity : 0 ≤ 3 * egloScaleB n m)
  have hTermD := mul_le_mul_of_nonneg_left hEgoodLe (by have := egloScaleB_pos n m; positivity :
    0 ≤ 4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2))
  have hAngPart : ((3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) ≤
      (ε_osc / (2 * C_pre)) * Real.log (n : ℝ) := by
    have h2 : (2 * (3000 + 600 * (Fintype.card FixedMacroKey : ℝ))) / (D_ang : ℝ) ≤ ε_osc / (2 * C_pre) := by
      rw [div_le_div_iff₀ hDangPos (by positivity)]
      have h3 := (div_le_iff₀ hDangPos).mp hAngSmall
      rw [hCangEq] at h3
      linarith only [h3, show (2 * (3000 + 600 * (Fintype.card FixedMacroKey : ℝ))) * (2 * C_pre) =
          4 * C_pre * (3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) by ring]
    calc ((3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ))
        ≤ ((3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) / (D_ang : ℝ)) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hOneAddLog (by positivity)
      _ = ((2 * (3000 + 600 * (Fintype.card FixedMacroKey : ℝ))) / (D_ang : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ (ε_osc / (2 * C_pre)) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right h2 hLogPos.le
  have hRemPart : C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)) ≤
      (ε_osc / (4 * C_pre)) * Real.log (n : ℝ) := by
    have h1 : C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) ≤ ε_osc / (8 * C_pre) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_pre)]
      have hPowNN : 0 ≤ (1 + 1 / α) * (n : ℝ) ^ (-α) := by positivity
      have hLe : C_pre * C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) ≤
          C_pre * (C_rem_base + 1) * (1 + 1 / α) * (n : ℝ) ^ (-α) := by
        have hP : 0 ≤ C_pre * ((1 + 1 / α) * (n : ℝ) ^ (-α)) := mul_nonneg hCprePos.le hPowNN
        have hEq : C_pre * (C_rem_base + 1) * (1 + 1 / α) * (n : ℝ) ^ (-α) =
            C_pre * C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) + C_pre * ((1 + 1 / α) * (n : ℝ) ^ (-α)) := by ring
        linarith only [hP, hEq]
      linarith only [hLe, hNegAlphaSmall]
    calc C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))
        ≤ (ε_osc / (8 * C_pre)) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul h1 hOneAddLog (by linarith only [hLogGe1]) (by positivity)
      _ = (ε_osc / (4 * C_pre)) * Real.log (n : ℝ) := by ring
  have hS : 0 ≤ egloScaleB n m * ((n : ℝ) ^ 2) := by have := egloScaleB_pos n m; positivity
  have hCombine5 :
      3 * egloScaleB n m *
        ((K_ref : ℝ) *
          (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 *
            (8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
           (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) *
            (((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
             2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))) +
      (egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ)) / ((a_min / 2) * ((n : ℝ) ^ 2))) * egloScaleB n m *
        (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) +
      4 * egloScaleB n m *
        ((8 * (n : ℝ) * ((4 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
         (16 * ((n / (4 * R_strip) + 1 : ℕ) : ℝ)) *
           ((2 * (n : ℝ) / (R_disk : ℝ)) *
             (((4 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
              2 * ((4 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2))) +
      4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) *
        (5 + δ_C * (2 * (1 + Real.log (n : ℝ)) + E_mob) +
         (2 * (n : ℝ) / (R_disk : ℝ)) *
           (E_mob + 2 * ((8 * ((n / M_dir : ℕ) : ℝ) + 4 * ((RB2 + 1 : ℕ) : ℝ)) / (R_disk : ℝ)))) +
      2 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * (K_ref : ℝ) * ((K_bdy : ℝ) * (m : ℝ)) * egloScaleB n m *
        ((4 * (n : ℝ) / (R_disk : ℝ)) * (1 + Real.log (n : ℝ))) ≤
      (egloScaleB n m * ((n : ℝ) ^ 2)) *
        (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
         ((3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
         C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) := by
    have hCoeffUp : ∀ c : ℝ, 0 ≤ c →
        c * egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) ≤
        (egloScaleB n m * ((n : ℝ) ^ 2)) * (c * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) := by
      intro c hc
      have h1 : c ≤ c * (1 + 1 / α) := le_mul_of_one_le_right hc hA1
      have h2 := mul_le_mul_of_nonneg_right h1
        (by have := egloScaleB_pos n m; positivity : 0 ≤ (egloScaleB n m * ((n : ℝ) ^ 2)) * ((n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))))
      linarith only [h2,
        show c * ((egloScaleB n m * ((n : ℝ) ^ 2)) * ((n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)))) =
          c * egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) by ring,
        show c * (1 + 1 / α) * ((egloScaleB n m * ((n : ℝ) ^ 2)) * ((n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)))) =
          (egloScaleB n m * ((n : ℝ) ^ 2)) * (c * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) by ring]
    have hAUp := le_trans hTermA3 (le_of_eq_of_le (by ring)
      (hCoeffUp (3 * (K_ref : ℝ) * (40000 + 600 * (K_bdy : ℝ))) (by positivity)))
    have hBUp := le_trans hTermB (hCoeffUp (96 * (K_bdy : ℝ) / a_min) (by positivity))
    have hEUp := le_trans hTermE (hCoeffUp (64 * (Fintype.card FixedMacroKey : ℝ) * (K_ref : ℝ) * (K_bdy : ℝ) * (D_ang : ℝ)) (by positivity))
    have hCUp : egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
          (3000 / (D_ang : ℝ) + (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α)) ≤
        (egloScaleB n m * ((n : ℝ) ^ 2)) *
          ((3000 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
           (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) := by
      have h1 := hCoeffUp (64 + 60000 * ((D_ang : ℝ) ^ 3)) (by positivity)
      linarith only [h1,
        show egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) *
            (3000 / (D_ang : ℝ) + (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (n : ℝ) ^ (-α)) =
          (egloScaleB n m * ((n : ℝ) ^ 2)) * ((3000 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ))) +
          (64 + 60000 * ((D_ang : ℝ) ^ 3)) * egloScaleB n m * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) by ring,
        show (egloScaleB n m * ((n : ℝ) ^ 2)) *
            ((3000 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
             (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) =
          (egloScaleB n m * ((n : ℝ) ^ 2)) * ((3000 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ))) +
          (egloScaleB n m * ((n : ℝ) ^ 2)) *
            ((64 + 60000 * ((D_ang : ℝ) ^ 3)) * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) by ring]
    have hDUp : 4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) *
          (5 + (150 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
            ((1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α)) ≤
        (egloScaleB n m * ((n : ℝ) ^ 2)) *
          (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
           (600 * (Fintype.card FixedMacroKey : ℝ) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
           4 * (Fintype.card FixedMacroKey : ℝ) *
             (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) *
             (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) := by
      have hL1 : ((1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α) ≤
          (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)) := by
        have h1 : (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2) ≤
            20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2) := by linarith only
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 + 1 / α) * (n : ℝ) ^ (-α))
        have h3 := mul_le_mul_of_nonneg_left hLog1 (by positivity : 0 ≤ (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α))
        linarith only [h2, h3]
      have hM := mul_le_mul_of_nonneg_left hL1 (by have := egloScaleB_pos n m; positivity : 0 ≤ 4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2))
      linarith only [hM,
        show 4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) *
            (5 + (150 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
              ((1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α)) =
          (egloScaleB n m * ((n : ℝ) ^ 2)) * (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
            (600 * (Fintype.card FixedMacroKey : ℝ) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ))) +
          4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) *
            (((1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) * (1 + 1 / α) * (n : ℝ) ^ (-α)) by ring,
        show (egloScaleB n m * ((n : ℝ) ^ 2)) *
            (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
             (600 * (Fintype.card FixedMacroKey : ℝ) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
             4 * (Fintype.card FixedMacroKey : ℝ) *
               (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) *
               (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) =
          (egloScaleB n m * ((n : ℝ) ^ 2)) * (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
            (600 * (Fintype.card FixedMacroKey : ℝ) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ))) +
          4 * (Fintype.card FixedMacroKey : ℝ) * egloScaleB n m * ((n : ℝ) ^ 2) *
            ((20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) *
              (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) by ring]
    have hTot := add_le_add (add_le_add (add_le_add (add_le_add hAUp hBUp) (le_trans hTermC hCUp)) (le_trans hTermD hDUp)) hEUp
    have hSumR :
        (egloScaleB n m * ((n : ℝ) ^ 2)) * (3 * (K_ref : ℝ) * (40000 + 600 * (K_bdy : ℝ)) * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) +
        (egloScaleB n m * ((n : ℝ) ^ 2)) * (96 * (K_bdy : ℝ) / a_min * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) +
        (egloScaleB n m * ((n : ℝ) ^ 2)) * ((3000 / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
          (64 + 60000 * ((D_ang : ℝ) ^ 3)) * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) +
        (egloScaleB n m * ((n : ℝ) ^ 2)) * (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
          (600 * (Fintype.card FixedMacroKey : ℝ) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
          4 * (Fintype.card FixedMacroKey : ℝ) * (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) *
            (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) +
        (egloScaleB n m * ((n : ℝ) ^ 2)) * (64 * (Fintype.card FixedMacroKey : ℝ) * (K_ref : ℝ) * (K_bdy : ℝ) * (D_ang : ℝ) *
          (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) =
        (egloScaleB n m * ((n : ℝ) ^ 2)) *
          (4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
           ((3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
           C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ))) := by
      rw [hCremEq]; ring
    linarith only [hTot, hSumR]
  have hSumParts :
      4 * (Fintype.card FixedMacroKey : ℝ) * 5 +
      ((3000 + 600 * (Fintype.card FixedMacroKey : ℝ)) / (D_ang : ℝ)) * (1 + Real.log (n : ℝ)) +
      C_rem_base * (1 + 1 / α) * (n : ℝ) ^ (-α) * (1 + Real.log (n : ℝ)) ≤
      (ε_osc / C_pre) * Real.log (n : ℝ) := by
    have hEq : (ε_osc / (4 * C_pre)) * Real.log (n : ℝ) + (ε_osc / (2 * C_pre)) * Real.log (n : ℝ) +
        (ε_osc / (4 * C_pre)) * Real.log (n : ℝ) = (ε_osc / C_pre) * Real.log (n : ℝ) := by ring
    linarith only [hConst5, hAngPart, hRemPart, hEq]
  have hFinalMul := mul_le_mul_of_nonneg_left hSumParts hS
  linarith only [hCombine5, hFinalMul, show (egloScaleB n m * ((n : ℝ) ^ 2)) * ((ε_osc / C_pre) * Real.log (n : ℝ)) =
      (ε_osc / C_pre) * egloScaleB n m * ((n : ℝ) ^ 2) * Real.log (n : ℝ) by ring]

set_option maxHeartbeats 1600000 in
/-- **FINAL ASYMPTOTIC COORDINATE-2 MACRO OSCILLATION THEOREM (`exists_Mdir_osc2_bound`)**:
    For ANY `p : ScheduleBase` and ANY `ε_osc > 0`, there exists an `n`-independent `M_osc2 > 0`
    such that for EVERY `M_dir ≥ M_osc2`, there exists `N_osc2 ≥ 3` such that for ALL `n ≥ N_osc2`,
    at `RB2 = ⌊n^{η₁}⌋` and `m = egloMicroGridM p n`, `osc2_macro_err` of
    `egloBand3_signed_drift_decomp_clean` satisfies:
    ```
      osc2_macro_err ≤ ε_osc * (ln n / n) * egloScaleB n m * C_Q_tot * e_k^{6/5} * q3 !
    ```
    PURE integer `D_ang` (`R_disk = n / D_ang`, `R_strip = n / D_ang²`, `M_osc2 = 16 * D_ang⁷`),
    ZERO `sorry`, ZERO `native_decide`, strictly standard axioms! -/
theorem exists_Mdir_osc2_bound (p : ScheduleBase) (hR0 : 1 ≤ p.R0)
    {ε_osc : ℝ} (hεOsc : 0 < ε_osc) :
    ∃ M_osc2 : ℕ, 0 < M_osc2 ∧ ∀ M_dir ≥ M_osc2,
      ∃ N_osc2 : ℕ, 3 ≤ N_osc2 ∧ ∀ n ≥ N_osc2, ∀ (hn : 0 < n),
        let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
        let m : ℕ := egloMicroGridM p n
        let hm : 0 < m := egloMicroGridM_pos p n
        let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        ∀ {N : ℕ} (k : Fin (N + 1)), k.1 ≤ Nat.floor (certMass * (n : ℝ)) →
        ∀ (st : FullProcessState n (PaperBand1LineIdx n p.R0))
          (B₃ : MicroSubCell p.R0 m) {ε_area C_Q_tot q3 : ℝ},
          0 ≤ ε_area → ε_area ≤ 1 / 2 → 0 ≤ C_Q_tot → 0 ≤ q3 →
          (∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
            (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 →
            0 < polyArea p.R0 M_dir c₂ ∧
            |polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) /
              ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) - 1| ≤ ε_area) →
          (∀ c₂ ∈ spec.A_cur k.1,
            (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
              concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ ≤
              ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ∧
            (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0) →
          (∀ c₂ ∈ spec.A_cur k.1, ∀ ij : Fin m × Fin m,
            |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| ≤
              C_Q_tot * egloScaleB n m *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ *
                (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) →
          (∑ c₂ ∈ spec.A_cur k.1,
            let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
            let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
            (spec.pCell k.1 c₂ / Q2) *
              ∑ K₁ : FixedMacroKey,
                (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
                  |∑ ij : Fin m × Fin m,
                    (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                     egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                      egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) ≤
          ε_osc * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * C_Q_tot *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 := by
  -- Choose pure `n`-independent `D_ang` and `M_osc2 = 16 * D_ang ^ 7`!
  let C_pre : ℝ := 204800000000
  let C_ang : ℝ := C_pre * 2 * (3000 + 600 * (Fintype.card FixedMacroKey : ℝ))
  let D_ang : ℕ := max 16 (Nat.ceil (2 * C_ang / ε_osc))
  have hDang16 : 16 ≤ D_ang := le_max_left _ _
  have hDangPos : (0 : ℝ) < (D_ang : ℝ) := by exact_mod_cast (by omega : 0 < D_ang)
  refine ⟨16 * D_ang ^ 7, by positivity, fun M_dir hMdir => ?_⟩
  have hMpos : 0 < M_dir := lt_of_lt_of_le (by positivity) hMdir
  obtain ⟨a_min, haMinPos, haMinLe⟩ := exists_min_pos_polyArea p.R0 M_dir
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaLt : p.eta1 < 1 / 7 := p.eta1_lt_one_div_seven
  let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
  let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
  -- Choose `n`-threshold `N_osc2` so every `n`-decaying term is `≤ (ε_osc / 2) / C_pre * ln n`!
  -- Using exponent `α := p.eta1 / 18 > 0`, every sub-leading term is `≤ C_rem * n^{-α}` (absorbing `ln n ≤ n^{α} / α`)!
  let α : ℝ := p.eta1 / 18
  have hαPos : 0 < α := by positivity
  let C_rem_base : ℝ :=
    3 * (K_ref : ℝ) * (40000 + 600 * (K_bdy : ℝ)) +
    (96 * (K_bdy : ℝ) / a_min) +
    (64 + 60000 * ((D_ang : ℝ) ^ 3)) +
    4 * (Fintype.card FixedMacroKey : ℝ) *
      (20 + (1200 * (D_ang : ℝ) + 1200) * 600 + 64 * ((D_ang : ℝ) ^ 2)) +
    64 * (Fintype.card FixedMacroKey : ℝ) * (K_ref : ℝ) * (K_bdy : ℝ) * (D_ang : ℝ)
  have hCremNN : 0 ≤ C_rem_base := by positivity
  let N_geo : ℕ := Nat.ceil ((64 * ((D_ang : ℝ) ^ 2) + 64) ^ (1 / (1 - p.eta1))) + 100
  let N_m : ℕ := Nat.ceil ((64 * ((D_ang : ℝ) ^ 2) + 64) ^ (3 / p.eta1)) + 100
  let N_r : ℕ := Nat.ceil ((64 * ((D_ang : ℝ) ^ 2) + 64) ^ (1 / (1 - (2 / 9 : ℝ) * p.eta1))) + 100
  let N_k : ℕ := Nat.ceil ((16 : ℝ) ^ (6 / p.eta1)) + 100
  let N_rb : ℕ := Nat.ceil ((16 : ℝ) ^ (1 / p.eta1)) + 100
  let N_dec : ℕ := Nat.ceil (((8 * C_pre * (C_rem_base + 1) * (1 + 1 / α)) / ε_osc + 2) ^ (1 / α)) + 100
  let N_log : ℕ := Nat.ceil (Real.exp (4 * C_pre * (4 * (Fintype.card FixedMacroKey : ℝ) * 10 + 1) / ε_osc + 2)) + 100
  let N_osc2 : ℕ := max 100 (max N_geo (max N_m (max N_r (max N_k (max N_rb (max N_dec N_log))))))
  refine ⟨N_osc2, le_trans (by decide : 3 ≤ 100) (le_max_left _ _), fun n hnGe hn => ?_⟩
  intro RB2 m hm spec N k hkN st B₃ ε_area C_Q_tot q3 hε0 hεHalf hCQtot0 hq30 hAreaAcc hOpenLo hDeltaQ
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hnGe
  have hn2 : 2 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogGe1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    linarith [Real.exp_one_lt_three, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 3 ≤ n)]
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hOneAddLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  -- Step 1: Factor `(spec.pCell / Q2) * qHat2 ≤ 640000 / n²` and `fixedMacroStepDensity / n ≤ 320000 / n`!
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := by
    intro c₂ hc₂
    change c₂ ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) p.R0 M_dir (certStageOfStep n k.1) at hc₂
    unfold unifiedStageActiveCellsGen at hc₂
    by_cases h1 : (certStageOfStep n k.1).1 < 10000
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp hc₂).1
  let nonEmptySq : PaperRefinedCell p.R0 → Finset (Fin m × Fin m) := fun c₂ =>
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
  have hReduceToGeom :
      (∑ c₂ ∈ spec.A_cur k.1,
        let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
        let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
        (spec.pCell k.1 c₂ / Q2) *
          ∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m,
                (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) ≤
      (C_pre / ((n : ℝ) ^ 3)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
        (∑ c₂ ∈ spec.A_cur k.1, ∑ K₁ : FixedMacroKey,
          egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
            |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c₂ hc₂ => ?_
    set Q2 : ℝ := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
    set N2 : ℝ := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
    set qHat2 : ℝ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
    have hLo2 := (hOpenLo c₂ hc₂).1
    have hNe2 := (hOpenLo c₂ hc₂).2
    have hQ2Pos : 0 < Q2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : 0 < N2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    have hA2 := hAreaAcc c₂ (hActSub hc₂) hC2Ne
    have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
    have hPC2 : spec.pCell k.1 c₂ = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ * polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hc₂
    have hP2DivQ2 : (spec.pCell k.1 c₂ / Q2) * qHat2 ≤ 640000 / ((n : ℝ) ^ 2) := by
      have hDiv1 : qHat2 / Q2 ≤ 2 / N2 := by
        rw [div_le_div_iff₀ hQ2Pos hN2Pos]; linarith [hLo2, mul_comm N2 qHat2]
      have hArea2 : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2 ≤ 2 := by
        linarith [(abs_le.mp hA2.2).2, hεHalf]
      have hAreaDiv : polyArea p.R0 M_dir c₂ / N2 ≤ 2 / ((n : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
        have := (div_le_iff₀ hN2Pos).mp hArea2; linarith
      have hu2Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k.1) c₂ ≤ 160000 := stage_cell_velocity_le (certStageOfStep n k.1) c₂
      have hu2NN := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂
      calc (spec.pCell k.1 c₂ / Q2) * qHat2 = spec.pCell k.1 c₂ * (qHat2 / Q2) := by ring
        _ ≤ spec.pCell k.1 c₂ * (2 / N2) := mul_le_mul_of_nonneg_left hDiv1 hp2NN
        _ = 2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n k.1) c₂ * (polyArea p.R0 M_dir c₂ / N2) := by rw [hPC2]; ring
        _ ≤ 2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n k.1) c₂ * (2 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hAreaDiv (by positivity)
        _ ≤ 2 * (160000 : ℝ) * (2 / ((n : ℝ) ^ 2)) := by
            have := mul_le_mul_of_nonneg_right hu2Le (by positivity : (0 : ℝ) ≤ 2 * (2 / ((n : ℝ) ^ 2))); linarith
        _ = 640000 / ((n : ℝ) ^ 2) := by ring
    have hInnerK1 : ∀ K₁ : FixedMacroKey,
        (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
          |∑ ij : Fin m × Fin m,
            (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| ≤
        ((320000 : ℝ) / (n : ℝ)) * (C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) *
          (egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
            |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) := by
      intro K₁
      have hRhoLe : fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 K₁ ≤ 320000 := by
        let c0 : PaperRefinedCell 0 := ⟨K₁.1, K₁.2, fun _ => 0⟩
        exact unifiedStepCellDensity_le hn hkN c0
      have hRhoNN : 0 ≤ fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 K₁ := by
        let c0 : PaperRefinedCell 0 := ⟨K₁.1, K₁.2, fun _ => 0⟩
        exact unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c0
      have hRestr : (∑ ij : Fin m × Fin m,
            (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) =
          ∑ ij ∈ nonEmptySq c₂,
            (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hij => ?_
        have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ := by
          by_contra hNe; exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
        have hDQ0 : egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ = 0 := by
          unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet
          exact Finset.sum_eq_zero fun _ _ => by simp [hEmp]
        rw [hDQ0, mul_zero]
      rw [hRestr]
      have hAbsLe : |∑ ij ∈ nonEmptySq c₂,
            (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| ≤
          (C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) *
            (egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
              |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ij _ => ?_
        rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_left (hDeltaQ c₂ hc₂ ij)
          (abs_nonneg (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
            egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2))
        linarith [show |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
              egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2| *
              (C_Q_tot * egloScaleB n m * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) =
            C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
              (egloScaleB n m * |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) by ring]
      rw [mul_assoc]
      exact mul_le_mul (div_le_div_of_nonneg_right hRhoLe hnPos.le) hAbsLe (abs_nonneg _) (by positivity)
    have hSumK1 : (∑ K₁ : FixedMacroKey,
          (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) ≤
        ((320000 : ℝ) / (n : ℝ)) * C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
          (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
            |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) := by
      rw [← Finset.sum_mul, Finset.mul_sum]
      have h1 := Finset.sum_le_sum fun K₁ (_ : K₁ ∈ Finset.univ) => hInnerK1 K₁
      rw [← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hq30
      have hEq : ((320000 : ℝ) / (n : ℝ)) * (C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) *
          (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
            |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) * q3 =
        ∑ K₁ : FixedMacroKey, ((320000 : ℝ) / (n : ℝ)) * C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
          (egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
            |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
             egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun K₁ _ => by ring
      linarith only [h2, hEq]
    have hMulP : (spec.pCell k.1 c₂ / Q2) *
          (∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m,
                (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) ≤
        ((spec.pCell k.1 c₂ / Q2) * qHat2) *
          (((320000 : ℝ) / (n : ℝ)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
            (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
              |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|)) := by
      have h1 := mul_le_mul_of_nonneg_left hSumK1 (div_nonneg hp2NN hQ2Pos.le)
      linarith [show (spec.pCell k.1 c₂ / Q2) *
          (((320000 : ℝ) / (n : ℝ)) * C_Q_tot * qHat2 * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
            (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
              |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|)) =
        ((spec.pCell k.1 c₂ / Q2) * qHat2) *
          (((320000 : ℝ) / (n : ℝ)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
            (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
              |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|)) by ring]
    have hRestNN : 0 ≤ ((320000 : ℝ) / (n : ℝ)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
        (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
          |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) := by
      have hE := (Real.rpow_nonneg (egloEClock_pos p n k.1).le ((6 : ℝ) / 5))
      have hS : 0 ≤ ∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
          |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2| :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (egloScaleB_pos n m).le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      positivity
    calc _ ≤ (640000 / ((n : ℝ) ^ 2)) *
            (((320000 : ℝ) / (n : ℝ)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
              (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
                |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|)) :=
          le_trans hMulP (mul_le_mul_of_nonneg_right hP2DivQ2 hRestNN)
      _ = (C_pre / ((n : ℝ) ^ 3)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
            (∑ K₁ : FixedMacroKey, egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
              |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / N2|) := by
          dsimp only [C_pre]; ring
  -- Step 2: Instantiate `osc2_total_geom_sum_le` at `R_disk = n / D_ang`, `R_strip = n / D_ang²`,
  -- `R_bdy = max 1 ⌊n^{1 - 2η₁/9}⌋`, `K = max 1 ⌊n^{η₁/6}⌋`!
  set R_disk : ℕ := n / D_ang
  set R_strip : ℕ := n / (D_ang ^ 2)
  set R_bdy : ℕ := max 1 (Nat.floor ((n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1)))
  set K : ℕ := max 1 (Nat.floor ((n : ℝ) ^ (p.eta1 / 6)))
  -- Quantitative bounds on `n^{β}` from `N_osc2`!
  have hPowGe : ∀ {A β : ℝ}, 0 < A → 0 < β → (Nat.ceil (A ^ (1 / β)) : ℕ) ≤ n → A ≤ (n : ℝ) ^ β := by
    intro A β hA hβ hLe
    have h1 : A ^ (1 / β) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hLe)
    calc A = (A ^ (1 / β)) ^ β := by rw [← Real.rpow_mul hA.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) h1 hβ.le
  have hGeGeo : 64 * ((D_ang : ℝ) ^ 2) + 64 ≤ (n : ℝ) ^ (1 - p.eta1) :=
    hPowGe (by positivity) (by linarith) (by
      have := le_trans (le_max_left N_geo _) (le_trans (le_max_right 100 _) hnGe); dsimp only [N_geo] at this; omega)
  have hGeM : 64 * ((D_ang : ℝ) ^ 2) + 64 ≤ (n : ℝ) ^ (p.eta1 / 3) :=
    hPowGe (by positivity) (by positivity) (by
      have := le_trans (le_max_left N_m _) (le_trans (le_max_right N_geo _) (le_trans (le_max_right 100 _) hnGe))
      dsimp only [N_m] at this; rw [show (3 / p.eta1 : ℝ) = 1 / (p.eta1 / 3) by field_simp [hEtaPos.ne']] at this; omega)
  have hGeR : 64 * ((D_ang : ℝ) ^ 2) + 64 ≤ (n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1) :=
    hPowGe (by positivity) (by linarith) (by
      have := le_trans (le_max_left N_r _) (le_trans (le_max_right N_m _) (le_trans (le_max_right N_geo _) (le_trans (le_max_right 100 _) hnGe)))
      dsimp only [N_r] at this; omega)
  have hGeK : (16 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 6) :=
    hPowGe (by norm_num) (by positivity) (by
      have := le_trans (le_max_left N_k _) (le_trans (le_max_right N_r _) (le_trans (le_max_right N_m _) (le_trans (le_max_right N_geo _) (le_trans (le_max_right 100 _) hnGe))))
      dsimp only [N_k] at this; rw [show (6 / p.eta1 : ℝ) = 1 / (p.eta1 / 6) by field_simp [hEtaPos.ne']] at this; omega)
  have hGeRB : (16 : ℝ) ≤ (n : ℝ) ^ p.eta1 :=
    hPowGe (by norm_num) hEtaPos (by
      have := le_trans (le_max_left N_rb _) (le_trans (le_max_right N_k _) (le_trans (le_max_right N_r _) (le_trans (le_max_right N_m _) (le_trans (le_max_right N_geo _) (le_trans (le_max_right 100 _) hnGe)))))
      dsimp only [N_rb] at this; omega)
  have hGeDec : (8 * C_pre * (C_rem_base + 1) * (1 + 1 / α)) / ε_osc + 2 ≤ (n : ℝ) ^ α :=
    hPowGe (by positivity) hαPos (by
      have := le_trans (le_max_left N_dec _) (le_trans (le_max_right N_rb _) (le_trans (le_max_right N_k _) (le_trans (le_max_right N_r _) (le_trans (le_max_right N_m _) (le_trans (le_max_right N_geo _) (le_trans (le_max_right 100 _) hnGe))))))
      dsimp only [N_dec] at this; omega)
  have hGeLog : 4 * C_pre * (4 * (Fintype.card FixedMacroKey : ℝ) * 10 + 1) / ε_osc + 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (4 * C_pre * (4 * (Fintype.card FixedMacroKey : ℝ) * 10 + 1) / ε_osc + 2) ≤ (n : ℝ) := by
      have hL := le_trans (le_max_right N_dec N_log) (le_trans (le_max_right N_rb _) (le_trans (le_max_right N_k _) (le_trans (le_max_right N_r _) (le_trans (le_max_right N_m _) (le_trans (le_max_right N_geo _) (le_trans (le_max_right 100 _) hnGe))))))
      dsimp only [N_log] at hL
      have hCeilLe : Nat.ceil (Real.exp (4 * C_pre * (4 * (Fintype.card FixedMacroKey : ℝ) * 10 + 1) / ε_osc + 2)) ≤ n := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hCeilLe)
    exact (Real.le_log_iff_exp_le hnPos).mpr h1
  -- Two-sided bounds on `m, RB2, R_bdy, K, R_disk, R_strip`!
  have hDsqNN : (0 : ℝ) ≤ (D_ang : ℝ) ^ 2 := sq_nonneg (D_ang : ℝ)
  have hD1R : (1 : ℝ) ≤ (D_ang : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_ang)
  have hD16R : (16 : ℝ) ≤ (D_ang : ℝ) := by exact_mod_cast hDang16
  have hmBounds : (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
    have h1 : (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h2 : (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
      have hCeil1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) :=
        Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith only [this, hGeM, hDsqNN])
      have hMax : m = Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) := max_eq_right hCeil1
      rw [hMax]
      have hLt := Nat.ceil_lt_add_one (Real.rpow_nonneg hnPos.le (p.eta1 / 3))
      linarith only [hLt, hGeM, hDsqNN]
    exact ⟨h1, h2⟩
  have hRB2Bounds : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) ∧ (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧ 1 ≤ RB2 := by
    have hFl := Nat.floor_le (Real.rpow_nonneg hnPos.le p.eta1)
    have hLt := Nat.lt_floor_add_one ((n : ℝ) ^ p.eta1)
    have h1 : 1 ≤ RB2 := Nat.le_floor (by norm_num; linarith only [hGeRB])
    exact ⟨by linarith only [hLt, hGeRB], hFl, h1⟩
  have hRbdyBounds : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1) ≤ (R_bdy : ℝ) ∧
      (R_bdy : ℝ) ≤ (n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1) ∧ 1 ≤ R_bdy := by
    have hFl1 : 1 ≤ Nat.floor ((n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1)) :=
      Nat.le_floor (by norm_num; linarith only [hGeR, hDsqNN])
    have hEq : R_bdy = Nat.floor ((n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1)) := max_eq_right hFl1
    have hFl := Nat.floor_le (Real.rpow_nonneg hnPos.le (1 - (2 / 9 : ℝ) * p.eta1))
    have hLt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - (2 / 9 : ℝ) * p.eta1))
    rw [hEq]; exact ⟨by linarith only [hLt, hGeR, hDsqNN], hFl, hFl1⟩
  have hKBounds : (1 / 2 : ℝ) * (n : ℝ) ^ (p.eta1 / 6) ≤ (K : ℝ) ∧ (K : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 6) ∧ 1 ≤ K ∧ K ≤ n := by
    have hFl1 : 1 ≤ Nat.floor ((n : ℝ) ^ (p.eta1 / 6)) := Nat.le_floor (by norm_num; linarith only [hGeK])
    have hEq : K = Nat.floor ((n : ℝ) ^ (p.eta1 / 6)) := max_eq_right hFl1
    have hFl := Nat.floor_le (Real.rpow_nonneg hnPos.le (p.eta1 / 6))
    have hLt := Nat.lt_floor_add_one ((n : ℝ) ^ (p.eta1 / 6))
    have hPowLeN : (n : ℝ) ^ (p.eta1 / 6) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (p.eta1 / 6) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt])
        _ = (n : ℝ) := Real.rpow_one _
    have hFlLeN : Nat.floor ((n : ℝ) ^ (p.eta1 / 6)) ≤ n := by exact_mod_cast le_trans hFl hPowLeN
    rw [hEq]; exact ⟨by linarith only [hLt, hGeK], hFl, hFl1, hFlLeN⟩
  have hNGe64D2 : 64 * ((D_ang : ℝ) ^ 2) + 64 ≤ (n : ℝ) := by
    have hPowLe : (n : ℝ) ^ (1 - p.eta1) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 - p.eta1) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos])
        _ = (n : ℝ) := Real.rpow_one _
    linarith only [hGeGeo, hPowLe]
  have hRdiskBounds : (n : ℝ) / (2 * (D_ang : ℝ)) ≤ (R_disk : ℝ) ∧ (R_disk : ℝ) ≤ (n : ℝ) / (D_ang : ℝ) := by
    have hUp : (R_disk : ℝ) ≤ (n : ℝ) / (D_ang : ℝ) := Nat.cast_div_le
    have hLo : (n : ℝ) / (2 * (D_ang : ℝ)) ≤ (R_disk : ℝ) := by
      have hMod : (n : ℝ) < ((R_disk : ℝ) + 1) * (D_ang : ℝ) := by
        have h1 : D_ang * R_disk + n % D_ang = n := Nat.div_add_mod n D_ang
        have h2 : n % D_ang < D_ang := Nat.mod_lt n (by omega : 0 < D_ang)
        have hMul : (R_disk + 1) * D_ang = D_ang * R_disk + D_ang := by ring
        have h3 : n < (R_disk + 1) * D_ang := by omega
        exact_mod_cast h3
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hMod, hNGe64D2, hD1R]
    exact ⟨hLo, hUp⟩
  have hRstripBounds : (n : ℝ) / (2 * ((D_ang : ℝ) ^ 2)) ≤ (R_strip : ℝ) ∧ (R_strip : ℝ) ≤ (n : ℝ) / ((D_ang : ℝ) ^ 2) := by
    have hUp : (R_strip : ℝ) ≤ (n : ℝ) / ((D_ang : ℝ) ^ 2) := by
      have : ((D_ang ^ 2 : ℕ) : ℝ) = (D_ang : ℝ) ^ 2 := by push_cast; ring
      rw [← this]; exact Nat.cast_div_le
    have hLo : (n : ℝ) / (2 * ((D_ang : ℝ) ^ 2)) ≤ (R_strip : ℝ) := by
      have hMod : (n : ℝ) < ((R_strip : ℝ) + 1) * ((D_ang : ℝ) ^ 2) := by
        have h1 : D_ang ^ 2 * R_strip + n % (D_ang ^ 2) = n := Nat.div_add_mod n (D_ang ^ 2)
        have h2 : n % (D_ang ^ 2) < D_ang ^ 2 := Nat.mod_lt n (by positivity : 0 < D_ang ^ 2)
        have hMul : (R_strip + 1) * (D_ang ^ 2) = D_ang ^ 2 * R_strip + D_ang ^ 2 := by ring
        have h3 : n < (R_strip + 1) * (D_ang ^ 2) := by omega
        exact_mod_cast h3
      rw [div_le_iff₀ (by positivity)]
      linarith only [hMod, hNGe64D2, hDsqNN, show ((R_strip : ℝ) + 1) * ((D_ang : ℝ) ^ 2) = (R_strip : ℝ) * ((D_ang : ℝ) ^ 2) + (D_ang : ℝ) ^ 2 by ring]
    exact ⟨hLo, hUp⟩
  have h3m : 3 * m ≤ n := by
    have h1 : (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := hmBounds.2
    have h2 : (n : ℝ) ^ (p.eta1 / 3) * 6 ≤ (n : ℝ) := by
      have hProd : (n : ℝ) ^ (p.eta1 / 3) * (n : ℝ) ^ (1 - p.eta1) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hnPos]
        calc (n : ℝ) ^ (p.eta1 / 3 + (1 - p.eta1)) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos])
          _ = (n : ℝ) := Real.rpow_one _
      have h6 : (6 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1) := by linarith only [hGeGeo, hDsqNN]
      have hM := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hnPos.le (p.eta1 / 3))
      linarith only [hProd, hM]
    have h3 : (3 * m : ℝ) ≤ (n : ℝ) := by linarith only [h1, h2]
    exact_mod_cast h3
  have hRstripPos : 1 ≤ R_strip := by
    have : (1 : ℝ) ≤ (R_strip : ℝ) := le_trans (by
      rw [le_div_iff₀ (by positivity)]; linarith only [hNGe64D2, hDsqNN]) hRstripBounds.1
    exact_mod_cast this
  have hDiam : 4 * (n / M_dir + n / m + 1) ≤ R_strip := by
    have hDivM : ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (16 * ((D_ang : ℝ) ^ 2)) := by
      have h1 : ((n / M_dir : ℕ) : ℝ) ≤ (n : ℝ) / (M_dir : ℝ) := Nat.cast_div_le
      have hMGe : 16 * ((D_ang : ℝ) ^ 2) ≤ (M_dir : ℝ) := by
        have hPow : D_ang ^ 2 ≤ D_ang ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
        have hNat : 16 * D_ang ^ 2 ≤ M_dir := le_trans (Nat.mul_le_mul_left 16 hPow) hMdir
        exact_mod_cast hNat
      exact le_trans h1 (div_le_div_of_nonneg_left hnPos.le (by positivity) hMGe)
    have hDivm : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (64 * ((D_ang : ℝ) ^ 2)) := by
      have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
      have h2 : 64 * ((D_ang : ℝ) ^ 2) ≤ (m : ℝ) := by linarith only [hmBounds.1, hGeM]
      exact le_trans h1 (div_le_div_of_nonneg_left hnPos.le (by positivity) h2)
    have h1R : (1 : ℝ) ≤ (n : ℝ) / (64 * ((D_ang : ℝ) ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hNGe64D2]
    have hTot : ((4 * (n / M_dir + n / m + 1) : ℕ) : ℝ) ≤ (R_strip : ℝ) := by
      have hSum : ((n / M_dir : ℕ) : ℝ) + ((n / m : ℕ) : ℝ) + 1 ≤ (n : ℝ) / (8 * ((D_ang : ℝ) ^ 2)) := by
        have hEq : (n : ℝ) / (16 * ((D_ang : ℝ) ^ 2)) + (n : ℝ) / (64 * ((D_ang : ℝ) ^ 2)) + (n : ℝ) / (64 * ((D_ang : ℝ) ^ 2)) =
            (3 / 32 : ℝ) * ((n : ℝ) / ((D_ang : ℝ) ^ 2)) := by ring
        have h8 : (n : ℝ) / (8 * ((D_ang : ℝ) ^ 2)) = (4 / 32 : ℝ) * ((n : ℝ) / ((D_ang : ℝ) ^ 2)) := by ring
        have hPos : 0 ≤ (n : ℝ) / ((D_ang : ℝ) ^ 2) := by positivity
        linarith only [hDivM, hDivm, h1R, hEq, h8, hPos]
      push_cast
      linarith only [hSum, hRstripBounds.1, show 4 * ((n : ℝ) / (8 * ((D_ang : ℝ) ^ 2))) = (n : ℝ) / (2 * ((D_ang : ℝ) ^ 2)) by ring]
    exact_mod_cast hTot
  have hSep : 4 * R_strip + 2 * (n / m) + 2 ≤ R_disk := by
    have h1 : ((4 * R_strip : ℕ) : ℝ) ≤ 4 * (n : ℝ) / ((D_ang : ℝ) ^ 2) := by
      push_cast; linarith only [hRstripBounds.2, show 4 * (n : ℝ) / ((D_ang : ℝ) ^ 2) = 4 * ((n : ℝ) / ((D_ang : ℝ) ^ 2)) by ring]
    have h2 : (4 * (n : ℝ)) / ((D_ang : ℝ) ^ 2) ≤ (n : ℝ) / (4 * (D_ang : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hDangPos) (by positivity)]
      have hSq : 16 * (D_ang : ℝ) ≤ (D_ang : ℝ) ^ 2 := by nlinarith only [hD16R, hDangPos]
      have hMul := mul_le_mul_of_nonneg_left hSq hnPos.le
      linarith only [hMul]
    have h3 : (2 * ((n / m : ℕ) : ℝ) + 2) ≤ (n : ℝ) / (4 * (D_ang : ℝ)) := by
      have hDm : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (64 * (D_ang : ℝ)) := by
        have h1' : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
        have h2' : 64 * (D_ang : ℝ) ≤ (m : ℝ) := by nlinarith only [hmBounds.1, hGeM, hD1R]
        exact le_trans h1' (div_le_div_of_nonneg_left hnPos.le (by positivity) h2')
      have h1' : (2 : ℝ) ≤ (n : ℝ) / (32 * (D_ang : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hNGe64D2, hD1R]
      have hPos : 0 ≤ (n : ℝ) / (D_ang : ℝ) := by positivity
      linarith only [hDm, h1', hPos,
        show 2 * ((n : ℝ) / (64 * (D_ang : ℝ))) + (n : ℝ) / (32 * (D_ang : ℝ)) = (1 / 16 : ℝ) * ((n : ℝ) / (D_ang : ℝ)) by ring,
        show (n : ℝ) / (4 * (D_ang : ℝ)) = (4 / 16 : ℝ) * ((n : ℝ) / (D_ang : ℝ)) by ring]
    have hTot : ((4 * R_strip + 2 * (n / m) + 2 : ℕ) : ℝ) ≤ (R_disk : ℝ) := by
      push_cast at h1 ⊢
      linarith only [h1, h2, h3, hRdiskBounds.1,
        show (n : ℝ) / (4 * (D_ang : ℝ)) + (n : ℝ) / (4 * (D_ang : ℝ)) = (n : ℝ) / (2 * (D_ang : ℝ)) by ring]
    exact_mod_cast hTot
  have hDiskRB : 4 * (RB2 + 1) ≤ R_disk := by
    have hRB : (RB2 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ p.eta1 := by linarith only [hRB2Bounds.2.1, hGeRB]
    have hMul : 8 * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) / (2 * (D_ang : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hProd : (n : ℝ) ^ p.eta1 * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) := by
        rw [← Real.rpow_add hnPos, add_sub_cancel, Real.rpow_one]
      have h16 : 16 * (D_ang : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1) := by nlinarith only [hGeGeo, hD1R]
      have hM := mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hnPos.le p.eta1)
      linarith only [hProd, hM, show 8 * (n : ℝ) ^ p.eta1 * (2 * (D_ang : ℝ)) = (n : ℝ) ^ p.eta1 * (16 * (D_ang : ℝ)) by ring]
    have hTot : ((4 * (RB2 + 1) : ℕ) : ℝ) ≤ (R_disk : ℝ) := by push_cast; linarith only [hRB, hMul, hRdiskBounds.1]
    exact_mod_cast hTot
  have hN2Min : ∀ c₂ ∈ spec.A_cur k.1,
      (a_min / 2) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
    intro c₂ hc₂
    have hNe : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 =>
      (hOpenLo c₂ hc₂).2 (by simp [Finset.card_eq_zero.mp h0])
    have hAcc := hAreaAcc c₂ (hActSub hc₂) hNe
    have hAGe : a_min ≤ polyArea p.R0 M_dir c₂ := haMinLe c₂ (hActSub hc₂) hAcc.1
    have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
      linarith [(abs_le.mp hAcc.2).2, hεHalf]
    have hCardPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)
    have h1 := (div_le_iff₀ hCardPos).mp hUp
    have h2 : a_min * ((n : ℝ) ^ 2) ≤ polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hAGe (sq_nonneg _)
    linarith
  -- Apply `osc2_total_geom_sum_le`!
  have hGeom := osc2_total_geom_sum_le (K := K) (R_bdy := R_bdy) (R_disk := R_disk) (R_strip := R_strip)
    hn2 hR0 hMpos hRB2Bounds.2.2 hm h3m hKBounds.2.2.1 hKBounds.2.2.2 hRbdyBounds.2.2 hRstripPos
    hDiam hSep hDiskRB (spec.A_cur k.1) hActSub (by positivity : 0 < (a_min / 2) * ((n : ℝ) ^ 2)) hN2Min B₃
  -- Step 3: Bound the 5 terms via opaque-parameter osc2_asymptotic_combine!
  have hAngSmall : C_ang / (D_ang : ℝ) ≤ ε_osc / 2 := by
    have h1 : 2 * C_ang / ε_osc ≤ (D_ang : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 16 _)
    rw [div_le_iff₀ hDangPos]
    have h2 := (div_le_iff₀ hεOsc).mp h1
    linarith
  have hGeomFinal :
      (∑ c₂ ∈ spec.A_cur k.1, ∑ K₁ : FixedMacroKey,
        egloScaleB n m * ∑ ij ∈ nonEmptySq c₂,
          |egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
           egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)|) ≤
      (ε_osc / C_pre) * egloScaleB n m * ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
    le_trans hGeom (osc2_asymptotic_combine
      hn100 hm h3m hDang16 hMdir hRstripPos (by omega)
      hEtaPos hEtaLt rfl haMinPos hεOsc (by dsimp only [C_pre]; norm_num)
      rfl rfl hGeK hGeRB hGeDec hGeLog hAngSmall hNGe64D2
      hmBounds hRB2Bounds hRbdyBounds hKBounds hRdiskBounds hRstripBounds)
  -- Final step: combine `hReduceToGeom` and `hGeomFinal`!
  have hPreNN : 0 ≤ (C_pre / ((n : ℝ) ^ 3)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 := by
    have hE := Real.rpow_nonneg (egloEClock_pos p n k.1).le ((6 : ℝ) / 5)
    dsimp only [C_pre]; positivity
  calc _ ≤ (C_pre / ((n : ℝ) ^ 3)) * C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 *
            ((ε_osc / C_pre) * egloScaleB n m * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
        le_trans hReduceToGeom (mul_le_mul_of_nonneg_left hGeomFinal hPreNN)
    _ = ε_osc * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * C_Q_tot *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * q3 := by
        have hCpreNe : C_pre ≠ 0 := by dsimp only [C_pre]; norm_num
        field_simp [hnPos.ne', hCpreNe]

end NoThreeInLine.Closure
