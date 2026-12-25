import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloFinalDischarge
import NoThreeInLine.Closure.ConcreteMissingHelpers3

/-!
# Sliver-Free Character-Energy Drift, Discrete Blaschke–Petkantschin & Schur Core (`ConcreteStkCharEnergyDrift`)

Provides the modular drift & analytic core for the stage-wise `2^D`-state `L²` character energy
`charEnergyStageInt` (Section 5.1 Eq. (48) & Section 7.2(4)) directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Discrete Grid Lines & Exact Blaschke–Petkantschin / Schur Kernel Bounds**:
   - `gridLineOfPair` + `band3GridLines`: canonical `Finset (Finset (Fin n × Fin n))` of all Band-3
     lattice lines (`rInfVec (primVec (w - v)) > RB2`) with exact uniqueness `gridLineOfPair_eq_of_mem`,
     collinear height invariance `rInfVec_primVec_eq_of_det2_zero`, and diagonal bound
     `sum_band3GridLines_card_le` (`≤ 2 * n²`).
   - `charEnergyStageInt_self_stage_bp_le`: exact self-stage (`s = s'`) Blaschke–Petkantschin
     lower bound via `DEM.discrete_blaschke_petkantschin_ge` with `χ(z) = addChar2D D₀ a (toZ z)`,
     yielding `-(2 / n^5) * band3IdealKernelForm ≤ (8 * 320000 * 160000 / n) * charEnergyStageInt`
     (ZERO `ln n`!).
   - `charEnergyStageInt_kernel_schur_le`: exact weighted Schur `L² → L²` bound via `DEM.schur_test_L2`
     + `band3CollinearPairs_biUnion` + `band3CollinearPairs_le_24_sq_log` (handling BOTH future-stage
     `s < s'` migration and relative `p₂ / Q₂ - u_s / (n² qHat₂)` perturbation at all `s ≤ s'`).
2. **Exact Signed Band-3 Character Drift Decomposition (`egloBand3_char_drift_decomp_signed`)**:
   - Isolates the signed interior coordinate-2 migration `MigInt` (over `fullMicroSquares`) on the LHS,
     leaving ONLY the boundary-sliver `bdySq` contribution plus Terms 1, 2, 3, 5, 6, 7 on the RHS!
3. **Initial Energy, `PhiStage` Barrier Growth, & Generalized Multi-Stage Extraction**:
   - `charEnergyStageInt_init_le`: `k = 0` bound from `microSubCell_char_re_im_le`;
   - `phiStage_sq_step_lower`: exact `PhiStage(j + 1)² - PhiStage(j)² ≥ 2.4 * p.c0 * (ln n / n) * PhiStage(j)²`;
   - `charEnergyStageInt_le_of_not_ruleStkCharIntActual_ge`: extraction for ALL `s' ≥ certStageOfStep n k.1`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Discrete Grid Lines, Blaschke–Petkantschin (`s = s'`), & Schur (`s ≤ s'`) Bounds -/

/-- Exact lattice line on `Fin n × Fin n` determined by two points `v, w`. -/
noncomputable def gridLineOfPair {n : ℕ} (v w : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun u => Collinear (toZ v) (toZ w) (toZ u)

lemma mem_gridLineOfPair_iff {n : ℕ} {v w u : Fin n × Fin n} :
    u ∈ gridLineOfPair v w ↔ Collinear (toZ v) (toZ w) (toZ u) := by
  simp [gridLineOfPair]

lemma left_mem_gridLineOfPair {n : ℕ} (v w : Fin n × Fin n) : v ∈ gridLineOfPair v w := by
  rw [mem_gridLineOfPair_iff, collinear_iff_det2_eq_zero]; unfold det2; ring

lemma right_mem_gridLineOfPair {n : ℕ} (v w : Fin n × Fin n) : w ∈ gridLineOfPair v w := by
  rw [mem_gridLineOfPair_iff, collinear_iff_det2_eq_zero]; unfold det2; ring

lemma toZ_sub_ne_zero {n : ℕ} {v w : Fin n × Fin n} (hNe : v ≠ w) :
    ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) ≠ (0, 0) := by
  intro hEq
  have h1 : (w.1.1 : ℤ) - (v.1.1 : ℤ) = 0 := congrArg Prod.fst hEq
  have h2 : (w.2.1 : ℤ) - (v.2.1 : ℤ) = 0 := congrArg Prod.snd hEq
  exact hNe (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Transitivity of collinearity on `ℤ × ℤ` when two points are distinct. -/
lemma collinear_of_collinear_pair {a b v w u : ℤ × ℤ} (hab : a ≠ b) (hvw : v ≠ w)
    (hv : Collinear a b v) (hw : Collinear a b w) :
    Collinear a b u ↔ Collinear v w u := by
  simp only [collinear_iff_det2_eq_zero] at hv hw ⊢
  unfold det2 at hv hw ⊢
  dsimp only at hv hw ⊢
  have hab' : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
    by_contra h; push Not at h; exact hab (Prod.ext (by omega) (by omega))
  have hvw' : w.1 - v.1 ≠ 0 ∨ w.2 - v.2 ≠ 0 := by
    by_contra h; push Not at h; exact hvw (Prod.ext (by omega) (by omega))
  constructor
  · intro hu
    -- Eliminate `(b - a)` using `hv, hw, hu`:
    have hId1 : (b.1 - a.1) * ((w.1 - v.1) * (u.2 - v.2) - (w.2 - v.2) * (u.1 - v.1)) =
        (u.1 - v.1) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) -
        (u.1 - v.1) * ((b.1 - a.1) * (w.2 - a.2) - (b.2 - a.2) * (w.1 - a.1)) +
        (w.1 - v.1) * ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) -
        (w.1 - v.1) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) := by ring
    have hId2 : (b.2 - a.2) * ((w.1 - v.1) * (u.2 - v.2) - (w.2 - v.2) * (u.1 - v.1)) =
        (u.2 - v.2) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) -
        (u.2 - v.2) * ((b.1 - a.1) * (w.2 - a.2) - (b.2 - a.2) * (w.1 - a.1)) +
        (w.2 - v.2) * ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) -
        (w.2 - v.2) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) := by ring
    rcases hab' with h1 | h2
    · rw [hv, hw, hu] at hId1; simp only [mul_zero, sub_zero, add_zero] at hId1
      exact (mul_eq_zero.mp hId1).resolve_left h1
    · rw [hv, hw, hu] at hId2; simp only [mul_zero, sub_zero, add_zero] at hId2
      exact (mul_eq_zero.mp hId2).resolve_left h2
  · intro hu
    have hId1 : (w.1 - v.1) * ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) =
        (b.1 - a.1) * ((w.1 - v.1) * (u.2 - v.2) - (w.2 - v.2) * (u.1 - v.1)) +
        (w.1 - v.1) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) +
        (u.1 - v.1) * ((b.1 - a.1) * (w.2 - a.2) - (b.2 - a.2) * (w.1 - a.1)) -
        (u.1 - v.1) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) := by ring
    have hId2 : (w.2 - v.2) * ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) =
        (b.2 - a.2) * ((w.1 - v.1) * (u.2 - v.2) - (w.2 - v.2) * (u.1 - v.1)) +
        (w.2 - v.2) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) +
        (u.2 - v.2) * ((b.1 - a.1) * (w.2 - a.2) - (b.2 - a.2) * (w.1 - a.1)) -
        (u.2 - v.2) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) := by ring
    rcases hvw' with h1 | h2
    · rw [hv, hw, hu] at hId1; simp only [mul_zero, sub_zero, add_zero] at hId1
      exact (mul_eq_zero.mp hId1).resolve_left h1
    · rw [hv, hw, hu] at hId2; simp only [mul_zero, sub_zero, add_zero] at hId2
      exact (mul_eq_zero.mp hId2).resolve_left h2

lemma gridLineOfPair_eq_of_mem {n : ℕ} {a b v w : Fin n × Fin n}
    (hab : a ≠ b) (hvw : v ≠ w) (hv : v ∈ gridLineOfPair a b) (hw : w ∈ gridLineOfPair a b) :
    gridLineOfPair a b = gridLineOfPair v w := by
  have habZ : toZ a ≠ toZ b := fun h => hab (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; unfold NoThreeInLine.Process.toZ at this; omega))
    (Fin.ext (by have := congrArg Prod.snd h; unfold NoThreeInLine.Process.toZ at this; omega)))
  have hvwZ : toZ v ≠ toZ w := fun h => hvw (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; unfold NoThreeInLine.Process.toZ at this; omega))
    (Fin.ext (by have := congrArg Prod.snd h; unfold NoThreeInLine.Process.toZ at this; omega)))
  ext u
  rw [mem_gridLineOfPair_iff, mem_gridLineOfPair_iff]
  exact collinear_of_collinear_pair habZ hvwZ (mem_gridLineOfPair_iff.mp hv) (mem_gridLineOfPair_iff.mp hw)

/-- Two parallel nonzero integer vectors have the exact same primitive `L∞` height `rInfVec (primVec _)`. -/
lemma rInfVec_primVec_eq_of_det2_zero {u v : ℤ × ℤ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0))
    (hDet : det2 u v = 0) :
    rInfVec (primVec u) = rInfVec (primVec v) := by
  set pu := primVec u
  set pv := primVec v
  have hpu : IsPrimitiveVec pu := isPrimitiveVec_primVec hu
  have hpv : IsPrimitiveVec pv := isPrimitiveVec_primVec hv
  have hDetP : det2 pu pv = 0 := by
    have hgu : (gcdVec u : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero hu).ne'
    have hgv : (gcdVec v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero hv).ne'
    have hMul : (gcdVec u : ℤ) * ((gcdVec v : ℤ) * det2 pu pv) = det2 u v := by
      rw [← det2_smul_right, ← det2_smul_left, mul_primVec_eq, mul_primVec_eq]
    rw [hDet] at hMul
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hgu)).resolve_left hgv
  have hEqMul : pu.1 * pv.2 = pu.2 * pv.1 := by unfold det2 at hDetP; linarith
  have hAbsEq : pu.1.natAbs * pv.2.natAbs = pu.2.natAbs * pv.1.natAbs := by
    have h := congrArg Int.natAbs hEqMul
    simpa [Int.natAbs_mul] using h
  have hCopU : Nat.Coprime pu.1.natAbs pu.2.natAbs := hpu
  have hCopV : Nat.Coprime pv.1.natAbs pv.2.natAbs := hpv
  have h1 : pu.1.natAbs ∣ pv.1.natAbs :=
    hCopU.dvd_of_dvd_mul_left ⟨pv.2.natAbs, by linarith⟩
  have h2 : pv.1.natAbs ∣ pu.1.natAbs :=
    hCopV.dvd_of_dvd_mul_left ⟨pu.2.natAbs, by linarith⟩
  have h3 : pu.2.natAbs ∣ pv.2.natAbs :=
    hCopU.symm.dvd_of_dvd_mul_left ⟨pv.1.natAbs, by linarith⟩
  have h4 : pv.2.natAbs ∣ pu.2.natAbs :=
    hCopV.symm.dvd_of_dvd_mul_left ⟨pu.1.natAbs, by linarith⟩
  have hEq1 : pu.1.natAbs = pv.1.natAbs := Nat.dvd_antisymm h1 h2
  have hEq2 : pu.2.natAbs = pv.2.natAbs := Nat.dvd_antisymm h3 h4
  unfold rInfVec
  rw [hEq1, hEq2]

/-- Canonical finite set of all Band-3 lattice lines on `Fin n × Fin n` (`rInfVec > RB2`). -/
noncomputable def band3GridLines (n RB2 : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  ((Finset.univ ×ˢ Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun vw =>
    vw.1 ≠ vw.2 ∧ RB2 < rInfVec (primVec ((vw.2.1.1 : ℤ) - (vw.1.1.1 : ℤ), (vw.2.2.1 : ℤ) - (vw.1.2.1 : ℤ)))).image
    fun vw => gridLineOfPair vw.1 vw.2

lemma mem_band3GridLines_iff_of_distinct {n RB2 : ℕ} {v w : Fin n × Fin n} (hNe : v ≠ w) :
    (gridLineOfPair v w ∈ band3GridLines n RB2) ↔
      RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))) := by
  constructor
  · intro hMem
    rcases Finset.mem_image.mp hMem with ⟨⟨a, b⟩, hab, hEq⟩
    rcases (Finset.mem_filter.mp hab).2 with ⟨habNe, hRB⟩
    have hvL : v ∈ gridLineOfPair a b := hEq ▸ left_mem_gridLineOfPair v w
    have hwL : w ∈ gridLineOfPair a b := hEq ▸ right_mem_gridLineOfPair v w
    have hColV := mem_gridLineOfPair_iff.mp hvL
    have hColW := mem_gridLineOfPair_iff.mp hwL
    have hDet0 : det2 ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1 : ℤ) - (a.2.1 : ℤ))
        ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
      rw [collinear_iff_det2_eq_zero] at hColV hColW
      unfold det2 at hColV hColW ⊢; unfold NoThreeInLine.Process.toZ at hColV hColW; dsimp only at hColV hColW ⊢; linarith
    have hR := rInfVec_primVec_eq_of_det2_zero (toZ_sub_ne_zero habNe) (toZ_sub_ne_zero hNe) hDet0
    omega
  · intro hRB
    exact Finset.mem_image.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNe, hRB⟩, rfl⟩

lemma sum_band3GridLines_ite_pair {n RB2 : ℕ} (w : Finset (Fin n × Fin n) → ℝ)
    {v₁ v₂ : Fin n × Fin n} (hNe : v₁ ≠ v₂) :
    (∑ L ∈ band3GridLines n RB2, if v₁ ∈ L ∧ v₂ ∈ L then w L else 0) =
      if RB2 < rInfVec (primVec ((v₂.1.1 : ℤ) - (v₁.1.1 : ℤ), (v₂.2.1 : ℤ) - (v₁.2.1 : ℤ))) then
        w (gridLineOfPair v₁ v₂)
      else 0 := by
  by_cases hRB : RB2 < rInfVec (primVec ((v₂.1.1 : ℤ) - (v₁.1.1 : ℤ), (v₂.2.1 : ℤ) - (v₁.2.1 : ℤ)))
  · rw [if_pos hRB]
    have hMem : gridLineOfPair v₁ v₂ ∈ band3GridLines n RB2 :=
      (mem_band3GridLines_iff_of_distinct hNe).mpr hRB
    rw [Finset.sum_eq_single (gridLineOfPair v₁ v₂)]
    · rw [if_pos ⟨left_mem_gridLineOfPair v₁ v₂, right_mem_gridLineOfPair v₁ v₂⟩]
    · intro L hL hLNe
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases Finset.mem_image.mp hL with ⟨⟨a, b⟩, hab, rfl⟩
      exact hLNe (gridLineOfPair_eq_of_mem (Finset.mem_filter.mp hab).2.1 hNe h1 h2)
    · intro hNot; exact absurd hMem hNot
  · rw [if_neg hRB]
    refine Finset.sum_eq_zero fun L hL => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases Finset.mem_image.mp hL with ⟨⟨a, b⟩, hab, rfl⟩
    have hEq := gridLineOfPair_eq_of_mem (Finset.mem_filter.mp hab).2.1 hNe h1 h2
    have hMem : gridLineOfPair v₁ v₂ ∈ band3GridLines n RB2 := hEq ▸ hL
    exact hRB ((mem_band3GridLines_iff_of_distinct hNe).mp hMem)

/-- Diagonal incidence bound: summing `|L|` over all Band-3 lines passing through `v` is `≤ 2 * n²`. -/
lemma sum_band3GridLines_card_le {n RB2 : ℕ} (v : Fin n × Fin n) :
    (∑ L ∈ band3GridLines n RB2, if v ∈ L then (L.card : ℝ) else 0) ≤ 2 * ((n : ℝ) ^ 2) := by
  let LV := (band3GridLines n RB2).filter fun L => v ∈ L
  have hFilt : (∑ L ∈ band3GridLines n RB2, if v ∈ L then (L.card : ℝ) else 0) =
      ∑ L ∈ LV, (L.card : ℝ) := by
    rw [Finset.sum_filter]
  rw [hFilt]
  have hEach : ∀ L ∈ LV, L.card ≤ 2 * (L.erase v).card := by
    intro L hL
    have hLMem : L ∈ band3GridLines n RB2 := (Finset.mem_filter.mp hL).1
    have hvL : v ∈ L := (Finset.mem_filter.mp hL).2
    rcases Finset.mem_image.mp hLMem with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hvL ⊢
    have habNe : a ≠ b := (Finset.mem_filter.mp hab).2.1
    have hCard2 : 2 ≤ (gridLineOfPair a b).card := by
      have hSub : ({a, b} : Finset (Fin n × Fin n)) ⊆ gridLineOfPair a b := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hEq | hb
        · rw [hEq]; exact left_mem_gridLineOfPair a b
        · rw [Finset.mem_singleton.mp hb]; exact right_mem_gridLineOfPair a b
      calc 2 = ({a, b} : Finset (Fin n × Fin n)).card := (Finset.card_pair habNe).symm
        _ ≤ _ := Finset.card_le_card hSub
    have hErase : (gridLineOfPair a b).card = (gridLineOfPair a b |>.erase v).card + 1 :=
      (Finset.card_erase_add_one hvL).symm
    omega
  have hDisj : (LV : Set (Finset (Fin n × Fin n))).PairwiseDisjoint (fun L => L.erase v) := by
    intro L₁ hL₁ L₂ hL₂ hNe
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have huNe : v ≠ u := (Finset.ne_of_mem_erase hu₁).symm
    have hv1 : v ∈ L₁ := (Finset.mem_filter.mp hL₁).2
    have hv2 : v ∈ L₂ := (Finset.mem_filter.mp hL₂).2
    have hu1 : u ∈ L₁ := Finset.mem_of_mem_erase hu₁
    have hu2 : u ∈ L₂ := Finset.mem_of_mem_erase hu₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hL₁).1 with ⟨⟨a₁, b₁⟩, hab₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hL₂).1 with ⟨⟨a₂, b₂⟩, hab₂, rfl⟩
    have h1 := gridLineOfPair_eq_of_mem (Finset.mem_filter.mp hab₁).2.1 huNe hv1 hu1
    have h2 := gridLineOfPair_eq_of_mem (Finset.mem_filter.mp hab₂).2.1 huNe hv2 hu2
    exact hNe (h1.trans h2.symm)
  have hSumNat : ∑ L ∈ LV, L.card ≤ 2 * (n ^ 2) := by
    calc ∑ L ∈ LV, L.card
        ≤ ∑ L ∈ LV, 2 * (L.erase v).card := Finset.sum_le_sum hEach
      _ = 2 * ∑ L ∈ LV, (L.erase v).card := (Finset.mul_sum _ _ _).symm
      _ = 2 * (LV.biUnion fun L => L.erase v).card := by rw [Finset.card_biUnion hDisj]
      _ ≤ 2 * (Finset.univ : Finset (Fin n × Fin n)).card :=
            Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.subset_univ _))
      _ = 2 * (n ^ 2) := by simp [sq]
  exact_mod_cast hSumNat

/-- Exact real part of `addChar2D D₀ a (toZ v) * conj (addChar2D D₀ a (toZ w))` equals `cos(2π a · (v - w) / D₀)`. -/
lemma addChar2D_mul_conj_re {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (v w : Fin n × Fin n) :
    (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (toZ v) *
      starRingEnd ℂ (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (toZ w))).re =
    Real.cos (2 * Real.pi *
      (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := by
  unfold addChar2D NoThreeInLine.Process.toZ
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  have hArg :
      ((2 * Real.pi * (((a.1.1 : ℤ) * (v.1.1 : ℤ) + (a.1.2 : ℤ) * (v.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I +
       (2 * Real.pi * (((a.1.1 : ℤ) * (w.1.1 : ℤ) + (a.1.2 : ℤ) * (w.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * -Complex.I) =
      ((2 * Real.pi * (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I) := by
    push_cast
    ring
  rw [hArg, Complex.exp_ofReal_mul_I_re]

/-- Exact interior Band-3 character migration bilinear form weighted by cell factor `α : PaperRefinedCell R0 → ℝ`. -/
noncomputable def band3WeightedKernelForm {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (α : PaperRefinedCell R0 → ℝ) : ℝ :=
  let s := certStageOfStep n k
  let ρ : PaperRefinedCell R0 → ℝ :=
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k
  let u_s' : PaperRefinedCell R0 → ℝ :=
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s'
  let u_s : PaperRefinedCell R0 → ℝ :=
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s
  ∑ c₃ ∈ paperRefinedCellFinset R0 M_dir,
    ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
      ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
          u_s' c₃ * charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm *
          (α c₂ * u_s c₂ * charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
              band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false)

/-- Point-level lookup of `u_s(c) * w_k(B)` on `fullMicroSquares` (0 outside full interior squares). -/
noncomputable def fullMicroWVal {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s : Fin 10594) (z : Fin n × Fin n) : ℝ :=
  let c := paperRefinedCellOfPt hn R0 M_dir z
  let ij : Fin m × Fin m := microSquareOfPt hn hm z
  if c ∈ paperRefinedCellFinset R0 M_dir ∧ ij ∈ fullMicroSquares hn R0 M_dir hm c then
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c *
      charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm
  else 0

lemma fullMicroSquares_disjoint_pts {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    {c₁ c₂ : PaperRefinedCell R0} {ij₁ ij₂ : Fin m × Fin m}
    (hNe : (c₁, ij₁) ≠ (c₂, ij₂)) :
    Disjoint (microSubCellPts hn R0 M_dir hm ⟨c₁, ij₁.1, ij₁.2⟩)
             (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  have h1' := (mem_microSubCellPts_iff hn R0 M_dir hm ⟨c₁, ij₁.1, ij₁.2⟩ z).mp h1
  have h2' := (mem_microSubCellPts_iff hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩ z).mp h2
  have hc : c₁ = c₂ := ((Finset.mem_filter.mp h1'.1).2).symm.trans (Finset.mem_filter.mp h2'.1).2
  have hij : ij₁ = ij₂ := by
    have hEq : (ij₁.1, ij₁.2) = (ij₂.1, ij₂.2) := h1'.2.symm.trans h2'.2
    exact Prod.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  exact hNe (Prod.ext hc hij)

lemma fullMicroWVal_eq_on_subcell {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s : Fin 10594)
    {c : PaperRefinedCell R0} (hc : c ∈ paperRefinedCellFinset R0 M_dir)
    {ij : Fin m × Fin m} (hij : ij ∈ fullMicroSquares hn R0 M_dir hm c)
    {z : Fin n × Fin n} (hz : z ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) :
    fullMicroWVal hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s z =
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c *
        charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm := by
  have hz' := (mem_microSubCellPts_iff hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ z).mp hz
  have hcEq : paperRefinedCellOfPt hn R0 M_dir z = c := (Finset.mem_filter.mp hz'.1).2
  have hijEq : microSquareOfPt hn hm z = ij := hz'.2
  unfold fullMicroWVal
  simp only [hcEq, hijEq, hc, hij, and_self, ↓reduceIte]

set_option maxHeartbeats 1600000 in
/-- **EXACT SELF-STAGE (`s = s'`) DISCRETE BLASCHKE–PETKANTSCHIN LOWER BOUND ON `charEnergyStageInt`**:
    Applies `DEM.discrete_blaschke_petkantschin_ge` to `band3GridLines n RB2` with
    `χ(z) = addChar2D D₀ a (toZ z)`, proving that the self-stage symmetric migration contribution
    is bounded above by `(8 * 320000 * 160000 / n) * charEnergyStageInt` (**ZERO `ln n`!**)! -/
theorem charEnergyStageInt_self_stage_bp_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ) {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let s := certStageOfStep n k;
    -(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s (fun _ => 1) ≤
      (8 * (320000 : ℝ) * (160000 : ℝ) / (n : ℝ)) *
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s) := by
  intro s
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ρ : PaperRefinedCell R0 → ℝ :=
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k
  have hρNN : ∀ c, 0 ≤ ρ c := fun c => unifiedStepCellDensityGen_nonneg _ _ _ _ n k c
  have hρLe : ∀ c, ρ c ≤ 320000 := fun c => unifiedStepCellDensity_le hn hkN c
  let F : (Fin n × Fin n) → ℝ := fullMicroWVal hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s
  let χ : (Fin n × Fin n) → ℂ := fun z => addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (toZ z)
  let wL : Finset (Fin n × Fin n) → ℝ := fun L =>
    ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ * ((L ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
  have hwNN : ∀ L ∈ band3GridLines n RB2, 0 ≤ wL L := fun L _ =>
    Finset.sum_nonneg fun c₁ _ => mul_nonneg (hρNN c₁) (Nat.cast_nonneg _)
  have hUnit : ∀ z ∈ (Finset.univ : Finset (Fin n × Fin n)), Complex.normSq (χ z) = 1 := fun z _ => by
    rw [Complex.normSq_eq_norm_sq, addChar2D_norm]; norm_num
  -- 1. Express `∑ z, (F z)²` and bound it by `160000 * n² * charEnergyStageInt`!
  let idxSet : Finset (PaperRefinedCell R0 × (Fin m × Fin m)) :=
    (paperRefinedCellFinset R0 M_dir).sigma (fun c => fullMicroSquares hn R0 M_dir hm c)
      |>.map ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩
  let P_int : Finset (Fin n × Fin n) :=
    idxSet.biUnion fun p => microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩
  have hDisjIdx : (idxSet : Set (PaperRefinedCell R0 × (Fin m × Fin m))).PairwiseDisjoint
      (fun p => microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩) :=
    fun p₁ _ p₂ _ hNe => fullMicroSquares_disjoint_pts hn R0 M_dir hm hNe
  have hFZeroOut : ∀ z : Fin n × Fin n, z ∉ P_int → F z = 0 := by
    intro z hzNot
    unfold F fullMicroWVal
    dsimp only
    split_ifs with hIn
    · exfalso
      apply hzNot
      refine Finset.mem_biUnion.mpr ⟨(paperRefinedCellOfPt hn R0 M_dir z, microSquareOfPt hn hm z), ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨⟨_, _⟩, Finset.mem_sigma.mpr ⟨hIn.1, hIn.2⟩, rfl⟩
      · rw [mem_microSubCellPts_iff]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩, rfl⟩
    · rfl
  have hFSqSum : (∑ z : Fin n × Fin n, (F z) ^ 2) ≤
      160000 * ((n : ℝ) ^ 2) * charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s) := by
    have hRest : (∑ z : Fin n × Fin n, (F z) ^ 2) = ∑ z ∈ P_int, (F z) ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hNot => by rw [hFZeroOut z hNot, sq, mul_zero]
    rw [hRest, Finset.sum_biUnion hDisjIdx]
    have hMap : (∑ p ∈ idxSet, ∑ z ∈ microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩, (F z) ^ 2) =
        ∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
            (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c *
              charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 := by
      have hSumIdx : ∀ g : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ,
          (∑ p ∈ idxSet, g p) =
            ∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, g (c, ij) := fun g => by
        dsimp only [idxSet]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
      rw [hSumIdx (fun p => ∑ z ∈ microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩, (F z) ^ 2)]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun ij hij => ?_
      have hCon : ∀ z ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩,
          (F z) ^ 2 = (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c *
            charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 := fun z hz => by
        dsimp only [F]
        rw [fullMicroWVal_eq_on_subcell hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s hc hij hz]
      rw [Finset.sum_congr rfl hCon, Finset.sum_const, nsmul_eq_mul]
    rw [hMap]
    unfold charEnergyStageInt
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have huNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c :=
      unifiedStageCellVelGen_nonneg _ _ _ _ c
    have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c ≤ 160000 :=
      stage_cell_velocity_le s c
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ij _ => ?_
    have hRNN : 0 ≤ ∑ σ : Band1StateSig R0,
        (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm σ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCardNN : (0 : ℝ) ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := Nat.cast_nonneg _
    have hEqR : 160000 * ((n : ℝ) ^ 2) * (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass s c * ((((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
        ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 +
         ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm σ) ^ 2))) =
        (160000 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c) *
          ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 +
           ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm σ) ^ 2) := by
      field_simp [hnPos.ne']
    rw [hEqR]
    have hUSq : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c ^ 2 ≤
        160000 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c := by
      nlinarith only [huNN, huLe]
    have hW2NN : 0 ≤ (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 := sq_nonneg _
    calc ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c *
            charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2
        = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c ^ 2 *
          ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 := by ring
      _ ≤ (160000 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c) *
          ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUSq hCardNN) hW2NN
      _ ≤ (160000 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c) *
          ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 +
           ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm σ) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hRNN)
              (mul_nonneg (mul_nonneg (by norm_num) huNN) hCardNN)
  -- 2. Rewrite `band3WeightedKernelForm` directly as a double sum over `Fin n × Fin n`!
  let bpForm : ℝ := ∑ z₂ : Fin n × Fin n, ∑ z₃ : Fin n × Fin n,
    if z₂ = z₃ then 0
    else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
      ∑ L ∈ band3GridLines n RB2, if z₂ ∈ L ∧ z₃ ∈ L then wL L else 0
  have hDiffBP : |band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s (fun _ => 1) - bpForm| ≤
      2 * (320000 : ℝ) * ((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2 := by
    -- Express `band3WeightedKernelForm` over `(z₃, z₂) ∈ P_int × P_int`:
    have hFormEq : band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s (fun _ => 1) =
        ∑ z₂ : Fin n × Fin n, ∑ z₃ : Fin n × Fin n,
          if z₂ = z₃ then 0
          else if RB2 < rInfVec (primVec ((z₃.1.1 : ℤ) - (z₂.1.1 : ℤ), (z₃.2.1 : ℤ) - (z₂.2.1 : ℤ))) then
            F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                (((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).erase z₂ |>.erase z₃).card : ℝ))
          else 0 := by
      unfold band3WeightedKernelForm
      -- First rewrite LHS as sum over `idxSet × idxSet`, then push `∑ v ∈ B₃` and `∑ w ∈ B₂` outward:
      have hLHS1 :
          (∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₃ *
                charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm *
              (1 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ *
                charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false)) =
          ∑ p₃ ∈ idxSet, ∑ p₂ ∈ idxSet,
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
              ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
                if w = v then 0
                else if RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) then
                  F w * F v * (χ v * starRingEnd ℂ (χ w)).re *
                    (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                      (((gridLineOfPair w v ∩ paperRefinedCellPts hn R0 M_dir c₁).erase w |>.erase v).card : ℝ))
                else 0 := by
        dsimp only [idxSet]
        simp only [Finset.sum_map, Finset.sum_sigma, Function.Embedding.coeFn_mk]
        refine Finset.sum_congr rfl fun c₃ hc₃ => Finset.sum_congr rfl fun ij₃ hij₃ => ?_
        refine Finset.sum_congr rfl fun c₂ hc₂ => Finset.sum_congr rfl fun ij₂ hij₂ => ?_
        -- Expand `band3CollinearPairsCos` into a sum over `w ∈ B₂` and `p ∈ c₁`:
        let B₃ := microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩
        let B₂ := microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩
        have hCosExp : ∀ c₁ : PaperRefinedCell R0, ∀ v ∈ B₃,
            band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) B₂ false =
            ∑ w ∈ B₂,
              if w = v then 0
              else if RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) then
                (χ v * starRingEnd ℂ (χ w)).re *
                  (((gridLineOfPair w v ∩ paperRefinedCellPts hn R0 M_dir c₁).erase w |>.erase v).card : ℝ)
              else 0 := by
          intro c₁ v _
          unfold band3CollinearPairsCos
          rw [Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hEq : w = v
          · rw [if_pos hEq]; refine Finset.sum_eq_zero fun p _ => by simp [hEq]
          · rw [if_neg hEq]
            have hCosEq : ∀ p : Fin n × Fin n,
                Real.cos (2 * Real.pi *
                  (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
                    (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) =
                (χ v * starRingEnd ℂ (χ w)).re := fun _ => (addChar2D_mul_conj_re D₀ a v w).symm
            by_cases hRB : RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
            · rw [if_pos hRB]
              have hPredEq : (paperRefinedCellPts hn R0 M_dir c₁).filter (fun p =>
                    v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
                    RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) =
                  ((gridLineOfPair w v ∩ paperRefinedCellPts hn R0 M_dir c₁).erase w).erase v := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_gridLineOfPair_iff]
                constructor
                · rintro ⟨hpC, hvp, _, hpw, hCol, _⟩
                  refine ⟨hvp.symm, hpw, ?_, hpC⟩
                  rw [collinear_iff_det2_eq_zero] at hCol ⊢
                  unfold det2 NoThreeInLine.Process.toZ at hCol ⊢; dsimp only at hCol ⊢
                  calc ((v.1.1 : ℤ) - (w.1.1 : ℤ)) * ((p.2.1 : ℤ) - (w.2.1 : ℤ)) -
                        ((v.2.1 : ℤ) - (w.2.1 : ℤ)) * ((p.1.1 : ℤ) - (w.1.1 : ℤ))
                      = ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) -
                        ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) := by ring
                    _ = 0 := hCol
                · rintro ⟨hpv, hpw, hCol, hpC⟩
                  have hCol' : Collinear (toZ v) (toZ p) (toZ w) := by
                    rw [collinear_iff_det2_eq_zero] at hCol ⊢
                    unfold det2 NoThreeInLine.Process.toZ at hCol ⊢; dsimp only at hCol ⊢
                    calc ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) -
                          ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ))
                        = ((v.1.1 : ℤ) - (w.1.1 : ℤ)) * ((p.2.1 : ℤ) - (w.2.1 : ℤ)) -
                          ((v.2.1 : ℤ) - (w.2.1 : ℤ)) * ((p.1.1 : ℤ) - (w.1.1 : ℤ)) := by ring
                      _ = 0 := hCol
                  have hDet0 : det2 ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))
                      ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
                    rw [collinear_iff_det2_eq_zero] at hCol'
                    unfold det2 at hCol' ⊢; unfold NoThreeInLine.Process.toZ at hCol'; dsimp only at hCol' ⊢
                    calc ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((v.2.1 : ℤ) - (w.2.1 : ℤ)) -
                          ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((v.1.1 : ℤ) - (w.1.1 : ℤ))
                        = -(((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) -
                            ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) := by ring
                      _ = -0 := congrArg Neg.neg hCol'
                      _ = 0 := neg_zero
                  have hR := rInfVec_primVec_eq_of_det2_zero (toZ_sub_ne_zero hpv.symm) (toZ_sub_ne_zero hEq) hDet0
                  exact ⟨hpC, hpv.symm, Ne.symm hEq, hpw, hCol', by omega⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← Finset.sum_filter, hPredEq]
              rw [Finset.sum_congr rfl fun p _ => hCosEq p, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · rw [if_neg hRB]
              refine Finset.sum_eq_zero fun p _ => ?_
              rw [if_neg]
              rintro ⟨hvp, _, _, hCol, hRBP⟩
              have hDet0 : det2 ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))
                  ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
                rw [collinear_iff_det2_eq_zero] at hCol
                unfold det2 at hCol ⊢; unfold NoThreeInLine.Process.toZ at hCol; dsimp only at hCol ⊢; linarith
              have hR := rInfVec_primVec_eq_of_det2_zero (toZ_sub_ne_zero hvp) (toZ_sub_ne_zero hEq) hDet0
              omega
        have hSwap1 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) B₂ false) =
            ∑ v ∈ B₃, ∑ w ∈ B₂,
              if w = v then 0
              else if RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) then
                (χ v * starRingEnd ℂ (χ w)).re *
                  (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                    (((gridLineOfPair w v ∩ paperRefinedCellPts hn R0 M_dir c₁).erase w |>.erase v).card : ℝ))
              else 0 := by
          have hStep : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                ∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) B₂ false) =
              ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ v ∈ B₃, ∑ w ∈ B₂,
                ρ c₁ * (if w = v then 0
                  else if RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) then
                    (χ v * starRingEnd ℂ (χ w)).re *
                      (((gridLineOfPair w v ∩ paperRefinedCellPts hn R0 M_dir c₁).erase w |>.erase v).card : ℝ)
                  else 0) := by
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [hCosExp c₁ v hv, Finset.mul_sum]
          rw [hStep, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hEq : w = v
          · simp [hEq]
          · by_cases hRB : RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
            · simp only [hEq, hRB, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c₁ _ => by ring
            · simp [hEq, hRB]
        rw [hSwap1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hFv := fullMicroWVal_eq_on_subcell hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s hc₃ hij₃ hv
        have hFw := fullMicroWVal_eq_on_subcell hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s hc₂ hij₂ hw
        dsimp only [F]
        rw [hFv, hFw]
        split_ifs <;> ring
      rw [hLHS1]
      -- Swap `p₃, p₂` and `v, w` and lift `P_int` to `Finset.univ` (`F = 0` outside `P_int`):
      let g : (Fin n × Fin n) → (Fin n × Fin n) → ℝ := fun z₂ z₃ =>
        if z₂ = z₃ then 0
        else if RB2 < rInfVec (primVec ((z₃.1.1 : ℤ) - (z₂.1.1 : ℤ), (z₃.2.1 : ℤ) - (z₂.2.1 : ℤ))) then
          F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              (((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).erase z₂ |>.erase z₃).card : ℝ))
        else 0
      have hBi : (∑ p₃ ∈ idxSet, ∑ p₂ ∈ idxSet,
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
              ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩, g w v) =
          ∑ z₂ ∈ P_int, ∑ z₃ ∈ P_int, g z₂ z₃ := by
        calc (∑ p₃ ∈ idxSet, ∑ p₂ ∈ idxSet,
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩, g w v)
            = ∑ p₂ ∈ idxSet, ∑ p₃ ∈ idxSet,
              ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩, g w v := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => Finset.sum_comm
          _ = ∑ p₂ ∈ idxSet, ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
              ∑ p₃ ∈ idxSet, ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩, g w v :=
              Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
          _ = ∑ z₂ ∈ P_int, ∑ z₃ ∈ P_int, g z₂ z₃ := by
              rw [Finset.sum_biUnion hDisjIdx]
              exact Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun w _ => (Finset.sum_biUnion hDisjIdx).symm
      rw [hBi]
      refine Finset.sum_subset (Finset.subset_univ P_int) ?_ |>.trans ?_
      · intro z₂ _ hNot
        refine Finset.sum_eq_zero fun z₃ _ => ?_
        dsimp only [g]; rw [hFZeroOut z₂ hNot]; split_ifs <;> ring
      · refine Finset.sum_congr rfl fun z₂ _ => ?_
        refine Finset.sum_subset (Finset.subset_univ P_int) fun z₃ _ hNot => ?_
        dsimp only [g]; rw [hFZeroOut z₃ hNot]; split_ifs <;> ring
    rw [hFormEq]
    dsimp only [bpForm]
    rw [← Finset.sum_sub_distrib]
    have hPerPair : ∀ z₂ z₃ : Fin n × Fin n,
        |(if z₂ = z₃ then (0 : ℝ)
          else if RB2 < rInfVec (primVec ((z₃.1.1 : ℤ) - (z₂.1.1 : ℤ), (z₃.2.1 : ℤ) - (z₂.2.1 : ℤ))) then
            F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                (((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).erase z₂ |>.erase z₃).card : ℝ))
          else 0) -
         (if z₂ = z₃ then 0
          else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
            ∑ L ∈ band3GridLines n RB2, if z₂ ∈ L ∧ z₃ ∈ L then wL L else 0)| ≤
        2 * (320000 : ℝ) * (|F z₂| * |F z₃|) := by
      intro z₂ z₃
      by_cases hEq : z₂ = z₃
      · simp only [hEq, ↓reduceIte, sub_self, abs_zero]; positivity
      · rw [if_neg hEq, if_neg hEq, sum_band3GridLines_ite_pair wL hEq]
        by_cases hRB : RB2 < rInfVec (primVec ((z₃.1.1 : ℤ) - (z₂.1.1 : ℤ), (z₃.2.1 : ℤ) - (z₂.2.1 : ℤ)))
        · rw [if_pos hRB, if_pos hRB, ← mul_sub, abs_mul, abs_mul, abs_mul]
          have hCos1 : |(χ z₃ * starRingEnd ℂ (χ z₂)).re| ≤ 1 := by
            rw [addChar2D_mul_conj_re]; exact Real.abs_cos_le_one _
          -- At most 2 points (`z₂`, `z₃`) are erased across ALL disjoint cells `c₁`:
          have hDiffW : |(∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                (((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).erase z₂ |>.erase z₃).card : ℝ)) -
              wL (gridLineOfPair z₂ z₃)| ≤ 2 * (320000 : ℝ) := by
            dsimp only [wL]
            rw [← Finset.sum_sub_distrib]
            have hEachC : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                |ρ c₁ * (((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).erase z₂ |>.erase z₃).card : ℝ) -
                 ρ c₁ * ((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)| ≤
                (320000 : ℝ) *
                  ((if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) +
                   (if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0)) := fun c₁ _ => by
              rw [← mul_sub, abs_mul, abs_of_nonneg (hρNN c₁)]
              set S := gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁
              have hCardDiff : ((S.card : ℝ) - (((S.erase z₂).erase z₃).card : ℝ)) ≤
                  (if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) +
                  (if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) := by
                have hSub1 : S.card ≤ (S.erase z₂).card + (if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then 1 else 0) := by
                  by_cases hz2 : z₂ ∈ S
                  · have hIn : z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ := (Finset.mem_inter.mp hz2).2
                    rw [if_pos hIn, Finset.card_erase_add_one hz2]
                  · rw [Finset.erase_eq_of_notMem hz2]; omega
                have hSub2 : (S.erase z₂).card ≤ ((S.erase z₂).erase z₃).card +
                    (if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then 1 else 0) := by
                  by_cases hz3 : z₃ ∈ S.erase z₂
                  · have hIn : z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz3)).2
                    rw [if_pos hIn, Finset.card_erase_add_one hz3]
                  · rw [Finset.erase_eq_of_notMem hz3]; omega
                have hNat : S.card ≤ ((S.erase z₂).erase z₃).card +
                    ((if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then 1 else 0) +
                     (if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then 1 else 0)) := by omega
                have hCast : (S.card : ℝ) ≤ (((S.erase z₂).erase z₃).card : ℝ) +
                    ((if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) +
                     (if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0)) := by
                  have hC : ((if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℕ) else 0 : ℕ) : ℝ) =
                      if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0 := by split_ifs <;> simp
                  have hC3 : ((if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℕ) else 0 : ℕ) : ℝ) =
                      if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0 := by split_ifs <;> simp
                  rw [← hC, ← hC3]; exact_mod_cast hNat
                linarith only [hCast]
              have hLeCard : (((S.erase z₂).erase z₃).card : ℝ) ≤ (S.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
              rw [abs_sub_comm, abs_of_nonneg (by linarith only [hLeCard])]
              exact mul_le_mul (hρLe c₁) hCardDiff (by linarith only [hLeCard]) (by norm_num)
            have hSumInd : ∀ z : Fin n × Fin n,
                (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, if z ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) ≤ 1 := by
              intro z
              calc _ = ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                        if c₁ = paperRefinedCellOfPt hn R0 M_dir z then (1 : ℝ) else 0 := by
                      refine Finset.sum_congr rfl fun c₁ _ => ?_
                      have hIff : z ∈ paperRefinedCellPts hn R0 M_dir c₁ ↔ c₁ = paperRefinedCellOfPt hn R0 M_dir z := by
                        simp [paperRefinedCellPts, eq_comm]
                      simp only [hIff]
                _ ≤ 1 := by
                      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
            calc _ ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                      (320000 : ℝ) * ((if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) +
                        (if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0)) :=
                    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hEachC)
              _ = (320000 : ℝ) *
                    ((∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, if z₂ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0) +
                     (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, if z₃ ∈ paperRefinedCellPts hn R0 M_dir c₁ then (1 : ℝ) else 0)) := by
                    rw [← Finset.mul_sum, Finset.sum_add_distrib]
              _ ≤ (320000 : ℝ) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add (hSumInd z₂) (hSumInd z₃)) (by norm_num)
              _ = 2 * (320000 : ℝ) := by ring
          calc |F z₂| * |F z₃| * |(χ z₃ * starRingEnd ℂ (χ z₂)).re| * _
              ≤ |F z₂| * |F z₃| * 1 * (2 * (320000 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hCos1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
                  hDiffW (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
            _ = 2 * (320000 : ℝ) * (|F z₂| * |F z₃|) := by ring
        · rw [if_neg hRB, if_neg hRB, mul_zero, sub_self, abs_zero]; positivity
    have hCS : (∑ z : Fin n × Fin n, |F z|) ^ 2 ≤ ((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) (fun _ => (1 : ℝ)) (fun z => |F z|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h1
      have hSqN : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
      rwa [hSqN] at h1
    calc _ ≤ ∑ z₂ : Fin n × Fin n,
            |(∑ z₃ : Fin n × Fin n,
                if z₂ = z₃ then 0
                else if RB2 < rInfVec (primVec ((z₃.1.1 : ℤ) - (z₂.1.1 : ℤ), (z₃.2.1 : ℤ) - (z₂.2.1 : ℤ))) then
                  F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
                    (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                      (((gridLineOfPair z₂ z₃ ∩ paperRefinedCellPts hn R0 M_dir c₁).erase z₂ |>.erase z₃).card : ℝ))
                else 0) -
              (∑ z₃ : Fin n × Fin n,
                if z₂ = z₃ then 0
                else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
                  ∑ L ∈ band3GridLines n RB2, if z₂ ∈ L ∧ z₃ ∈ L then wL L else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z₂ : Fin n × Fin n, ∑ z₃ : Fin n × Fin n, 2 * (320000 : ℝ) * (|F z₂| * |F z₃|) := by
            refine Finset.sum_le_sum fun z₂ _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun z₃ _ => hPerPair z₂ z₃)
      _ = 2 * (320000 : ℝ) * (∑ z : Fin n × Fin n, |F z|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (320000 : ℝ) * (((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2) :=
            mul_le_mul_of_nonneg_left hCS (by norm_num)
      _ = 2 * (320000 : ℝ) * ((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2 := by ring
  -- 3. Apply `DEM.discrete_blaschke_petkantschin_ge` to bound `-bpForm` by the diagonal term!
  have hBP := discrete_blaschke_petkantschin_ge (Finset.univ : Finset (Fin n × Fin n))
    (band3GridLines n RB2) (fun z L => z ∈ L) wL F χ hwNN hUnit
  have hDiag : (∑ z : Fin n × Fin n, (F z) ^ 2 * ∑ L ∈ band3GridLines n RB2, if z ∈ L then wL L else 0) ≤
      2 * (320000 : ℝ) * ((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2 := by
    have hWL : ∀ L : Finset (Fin n × Fin n), wL L ≤ (320000 : ℝ) * (L.card : ℝ) := fun L => by
      dsimp only [wL]
      have hDisjC : ((paperRefinedCellFinset R0 M_dir : Finset (PaperRefinedCell R0)) : Set _).PairwiseDisjoint
          (fun c₁ => L ∩ paperRefinedCellPts hn R0 M_dir c₁) := by
        intro c₁ _ c₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        exact hNe (((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2).symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      have hCardSum : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ((L ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)) ≤ (L.card : ℝ) := by
        have hNat : ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (L ∩ paperRefinedCellPts hn R0 M_dir c₁).card ≤ L.card := by
          rw [← Finset.card_biUnion hDisjC]
          exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
        exact_mod_cast hNat
      calc _ ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (320000 : ℝ) * ((L ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) :=
            Finset.sum_le_sum fun c₁ _ => mul_le_mul_of_nonneg_right (hρLe c₁) (Nat.cast_nonneg _)
        _ = (320000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((L ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (320000 : ℝ) * (L.card : ℝ) := mul_le_mul_of_nonneg_left hCardSum (by norm_num)
    calc _ ≤ ∑ z : Fin n × Fin n, (F z) ^ 2 * (2 * (320000 : ℝ) * ((n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            calc (∑ L ∈ band3GridLines n RB2, if z ∈ L then wL L else 0)
                ≤ ∑ L ∈ band3GridLines n RB2, if z ∈ L then (320000 : ℝ) * (L.card : ℝ) else 0 :=
                  Finset.sum_le_sum fun L _ => by split_ifs <;> [exact hWL L; exact le_rfl]
              _ = (320000 : ℝ) * ∑ L ∈ band3GridLines n RB2, if z ∈ L then (L.card : ℝ) else 0 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ => by split_ifs <;> ring
              _ ≤ (320000 : ℝ) * (2 * ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (sum_band3GridLines_card_le z) (by norm_num)
              _ = 2 * (320000 : ℝ) * ((n : ℝ) ^ 2) := by ring
      _ = 2 * (320000 : ℝ) * ((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2 := by
            rw [← Finset.sum_mul]; ring
  -- 4. Combine `-form ≤ -bpForm + |form - bpForm| ≤ 4 * 320000 * n² * ∑ F²` and scale by `2 / n^5`!
  have hNegLe : -band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s (fun _ => 1) ≤
      4 * (320000 : ℝ) * ((n : ℝ) ^ 2) * ∑ z : Fin n × Fin n, (F z) ^ 2 := by
    have hAbsLo := (abs_le.mp hDiffBP).1
    linarith only [hAbsLo, hBP, hDiag]
  have hScaled := mul_le_mul_of_nonneg_left
    (le_trans hNegLe (mul_le_mul_of_nonneg_left hFSqSum (by positivity)))
    (show 0 ≤ 2 / ((n : ℝ) ^ 5) by positivity)
  have hEqL : (2 / ((n : ℝ) ^ 5)) *
        (-band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s (fun _ => 1)) =
      -(2 / ((n : ℝ) ^ 5)) *
        band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s (fun _ => 1) := by ring
  have hEqR : (2 / ((n : ℝ) ^ 5)) *
        (4 * (320000 : ℝ) * ((n : ℝ) ^ 2) *
          (160000 * ((n : ℝ) ^ 2) * charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s))) =
      (8 * (320000 : ℝ) * (160000 : ℝ) / (n : ℝ)) *
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s) := by
    field_simp [hnPos.ne']; ring
  linarith only [hScaled, hEqL, hEqR]

set_option maxHeartbeats 1600000 in
/-- **EXACT WEIGHTED SCHUR `L² → L²` BOUND FOR `band3WeightedKernelForm` (ALL `s, s'`, ANY CELL WEIGHT `α`)**:
    Covers BOTH future-stage migration (`s < s'`, `α ≡ 1`) AND relative `p₂ / Q₂` perturbation (`s ≤ s'`,
    `|α c₂| ≤ ε_ratio`) in ONE unified `DEM.schur_test_L2` theorem! -/
theorem charEnergyStageInt_kernel_schur_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ)
    (hRB2 : 1 ≤ RB2) {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (α : PaperRefinedCell R0 → ℝ) {M_α : ℝ} (hMα0 : 0 ≤ M_α)
    (hαLe : ∀ c ∈ paperRefinedCellFinset R0 M_dir, |α c| ≤ M_α) :
    let hn : 0 < n := by omega
    let s := certStageOfStep n k
    |(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s' α| ≤
      M_α * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) *
        Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s)) *
        Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s')) := by
  intro hn s
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let ρ : PaperRefinedCell R0 → ℝ :=
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k
  have hρNN : ∀ c, 0 ≤ ρ c := fun c => unifiedStepCellDensityGen_nonneg _ _ _ _ n k c
  have hρLe : ∀ c, ρ c ≤ 320000 := fun c => unifiedStepCellDensity_le hn hkN c
  let u_s : PaperRefinedCell R0 → ℝ :=
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s
  let u_s' : PaperRefinedCell R0 → ℝ :=
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s'
  -- Index set `idxSet` = pairs `(c, ij)` with `c ∈ paperRefinedCellFinset`, `ij ∈ fullMicroSquares c`, `N_B > 0`:
  let allFull : Finset (PaperRefinedCell R0 × (Fin m × Fin m)) :=
    ((paperRefinedCellFinset R0 M_dir).sigma (fun c => fullMicroSquares hn R0 M_dir hm c)).map
      ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩
  let I_ne : Finset (PaperRefinedCell R0 × (Fin m × Fin m)) :=
    allFull.filter fun p => (microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card ≠ 0
  let μI : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
    u_s p.1 * (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
  let μJ : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
    u_s' p.1 * (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
  let x : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
    charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨p.1, p.2.1, p.2.2⟩ a isIm
  let K : (PaperRefinedCell R0 × (Fin m × Fin m)) → (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p₂ p₃ =>
    let N₂ := ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)
    let N₃ := ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)
    if N₂ = 0 ∨ N₃ = 0 then 0
    else (2 / ((n : ℝ) * N₂ * N₃)) * α p₂.1 *
      ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
        ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
          band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false
  -- 1. Show `(2 / n^5) * band3WeightedKernelForm = ∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * x p₃`:
  have hFormEq : (2 / ((n : ℝ) ^ 5)) *
        band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st a isIm s' α =
      ∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * x p₃ := by
    unfold band3WeightedKernelForm
    have hMapAll : (2 / ((n : ℝ) ^ 5)) *
        (∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
            u_s' c₃ * x (c₃, ij₃) * (α c₂ * u_s c₂ * x (c₂, ij₂)) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false)) =
        ∑ p₂ ∈ allFull, ∑ p₃ ∈ allFull, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * x p₃ := by
      have hLift : ∀ (f : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ),
          (∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, f (c, ij)) =
          ∑ p ∈ allFull, f p := fun f => by dsimp only [allFull]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
      rw [hLift (fun p₃ => ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
            u_s' p₃.1 * x (p₃.1, p₃.2) * (α c₂ * u_s c₂ * x (c₂, ij₂)) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false))]
      have hLiftIn : (∑ p₃ ∈ allFull,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              u_s' p₃.1 * x (p₃.1, p₃.2) * (α c₂ * u_s c₂ * x (c₂, ij₂)) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false)) =
          ∑ p₃ ∈ allFull, ∑ p₂ ∈ allFull,
            u_s' p₃.1 * x p₃ * (α p₂.1 * u_s p₂.1 * x p₂) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false) :=
        Finset.sum_congr rfl fun p₃ _ =>
          hLift (fun p₂ => u_s' p₃.1 * x p₃ * (α p₂.1 * u_s p₂.1 * x p₂) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false))
      rw [hLiftIn, Finset.mul_sum]
      have hPush2 : (∑ p₃ ∈ allFull, (2 / ((n : ℝ) ^ 5)) * ∑ p₂ ∈ allFull,
            u_s' p₃.1 * x p₃ * (α p₂.1 * u_s p₂.1 * x p₂) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false)) =
          ∑ p₃ ∈ allFull, ∑ p₂ ∈ allFull, (2 / ((n : ℝ) ^ 5)) *
            (u_s' p₃.1 * x p₃ * (α p₂.1 * u_s p₂.1 * x p₂) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false)) :=
        Finset.sum_congr rfl fun p₃ _ => Finset.mul_sum _ _ _
      rw [hPush2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
      dsimp only [μI, μJ, K]
      by_cases h2 : ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) = 0
      · have hEmp : microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩ = ∅ :=
          Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h2)
        have hCos0 : ∀ c₁ v, band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false = 0 := fun c₁ v => by
          unfold band3CollinearPairsCos; rw [hEmp, Finset.product_empty]; simp
        simp [h2, hCos0]
      · by_cases h3 : ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) = 0
        · have hEmp : microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩ = ∅ :=
            Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h3)
          simp [h3, hEmp]
        · rw [if_neg (by push Not; exact ⟨h2, h3⟩)]
          field_simp [hnPos.ne', h2, h3] <;> ring
    rw [hMapAll]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_ |>.trans ?_
    · intro p₂ hp₂ hNot
      have h0 : (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card = 0 := by
        by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨hp₂, hNe⟩)
      refine Finset.sum_eq_zero fun p₃ _ => by dsimp only [μI]; simp [h0]
    · refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_subset (Finset.filter_subset _ _) fun p₃ hp₃ hNot => ?_
      have h0 : (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card = 0 := by
        by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨hp₃, hNe⟩)
      dsimp only [μJ]; simp [h0]
  -- 2. Disjointness of `paperRefinedCellPts` and of `microSubCellPts` across `I_ne`:
  have hDisjCells : ((paperRefinedCellFinset R0 M_dir : Finset (PaperRefinedCell R0)) : Set _).PairwiseDisjoint
      (fun c₁ => paperRefinedCellPts hn R0 M_dir c₁) := by
    intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hDisjI : (I_ne : Set (PaperRefinedCell R0 × (Fin m × Fin m))).PairwiseDisjoint
      (fun p => microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩) :=
    fun p₁ _ p₂ _ hNe => fullMicroSquares_disjoint_pts hn R0 M_dir hm hNe
  -- Helper: pointwise triple sum `∑ c₁, ∑ p₃, ∑ v ∈ B₃, band3CollinearPairs v c₁ B₂ ≤ 24 * n² * log n * N₂`:
  have hBoundAbsK : ∀ p₂ ∈ I_ne, ∀ p₃ ∈ I_ne,
      |K p₂ p₃| ≤ M_α * (2 * (320000 : ℝ) / ((n : ℝ) *
        ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) *
        ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) *
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
    intro p₂ hp₂ p₃ hp₃
    have h2Ne : ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp₂).2
    have h3Ne : ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp₃).2
    have hp2Mem : p₂.1 ∈ paperRefinedCellFinset R0 M_dir := by
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hp₂).1 with ⟨⟨c, ij⟩, hSig, hEq⟩
      cases hEq; exact (Finset.mem_sigma.mp hSig).1
    dsimp only [K]; rw [if_neg (by push Not; exact ⟨h2Ne, h3Ne⟩), abs_mul, abs_mul]
    have hPos1 : 0 ≤ 2 / ((n : ℝ) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) *
        ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)) := by positivity
    rw [abs_of_nonneg hPos1]
    have hSumAbs : |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
          ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) false| ≤
        (320000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ => ?_)
      rw [abs_mul, abs_of_nonneg (hρNN c₁)]
      refine mul_le_mul (hρLe c₁) ?_ (abs_nonneg _) (by norm_num)
      exact le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false)
    have hM := mul_le_mul (mul_le_mul_of_nonneg_left (hαLe p₂.1 hp2Mem) hPos1) hSumAbs (abs_nonneg _) (by positivity)
    linarith only [hM,
      show 2 / ((n : ℝ) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) *
            ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)) * M_α *
            ((320000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ)) =
        M_α * (2 * (320000 : ℝ) / ((n : ℝ) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) *
            ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) *
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) by ring]
  -- 3. Symmetric row and column Schur bounds `M_row = M_col = M_α * 48 * 160000 * 320000 * (log n / n)`!
  let M_schur : ℝ := M_α * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
  have hPairSymm : ∀ (A B C : Finset (Fin n × Fin n)),
      (∑ v ∈ C, (band3CollinearPairs RB2 v A B : ℝ)) = ∑ w ∈ B, (band3CollinearPairs RB2 w A C : ℝ) := by
    intro A B C
    have hNat : ∑ v ∈ C, band3CollinearPairs RB2 v A B = ∑ w ∈ B, band3CollinearPairs RB2 w A C := by
      unfold band3CollinearPairs
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_comm (s := C), Finset.sum_comm (s := B)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      have hIff : (v ≠ a ∧ v ≠ w ∧ a ≠ w ∧ Collinear (toZ v) (toZ a) (toZ w) ∧
            RB2 < rInfVec (primVec ((a.1.1 : ℤ) - (v.1.1 : ℤ), (a.2.1 : ℤ) - (v.2.1 : ℤ)))) ↔
          (w ≠ a ∧ w ≠ v ∧ a ≠ v ∧ Collinear (toZ w) (toZ a) (toZ v) ∧
            RB2 < rInfVec (primVec ((a.1.1 : ℤ) - (w.1.1 : ℤ), (a.2.1 : ℤ) - (w.2.1 : ℤ)))) := by
        constructor
        · rintro ⟨hva, hvw, haw, hCol, hRB⟩
          have hCol' : Collinear (toZ w) (toZ a) (toZ v) := by
            rw [collinear_iff_det2_eq_zero] at hCol ⊢; unfold det2 NoThreeInLine.Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
          have hDet0 : det2 ((a.1.1 : ℤ) - (v.1.1 : ℤ), (a.2.1 : ℤ) - (v.2.1 : ℤ))
              ((a.1.1 : ℤ) - (w.1.1 : ℤ), (a.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
            rw [collinear_iff_det2_eq_zero] at hCol; unfold det2 at hCol ⊢; unfold NoThreeInLine.Process.toZ at hCol; dsimp only at hCol ⊢; linarith
          have hR := rInfVec_primVec_eq_of_det2_zero (toZ_sub_ne_zero hva) (toZ_sub_ne_zero haw.symm) hDet0
          exact ⟨haw.symm, hvw.symm, hva.symm, hCol', by omega⟩
        · rintro ⟨hwa, hwv, hav, hCol, hRB⟩
          have hCol' : Collinear (toZ v) (toZ a) (toZ w) := by
            rw [collinear_iff_det2_eq_zero] at hCol ⊢; unfold det2 NoThreeInLine.Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
          have hDet0 : det2 ((a.1.1 : ℤ) - (w.1.1 : ℤ), (a.2.1 : ℤ) - (w.2.1 : ℤ))
              ((a.1.1 : ℤ) - (v.1.1 : ℤ), (a.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
            rw [collinear_iff_det2_eq_zero] at hCol; unfold det2 at hCol ⊢; unfold NoThreeInLine.Process.toZ at hCol; dsimp only at hCol ⊢; linarith
          have hR := rInfVec_primVec_eq_of_det2_zero (toZ_sub_ne_zero hwa) (toZ_sub_ne_zero hav.symm) hDet0
          exact ⟨hav.symm, hwv.symm, hwa.symm, hCol', by omega⟩
      by_cases hC : v ≠ a ∧ v ≠ w ∧ a ≠ w ∧ Collinear (toZ v) (toZ a) (toZ w) ∧
          RB2 < rInfVec (primVec ((a.1.1 : ℤ) - (v.1.1 : ℤ), (a.2.1 : ℤ) - (v.2.1 : ℤ)))
      · rw [if_pos hC, if_pos (hIff.mp hC)]
      · rw [if_neg hC, if_neg (mt hIff.mpr hC)]
    exact_mod_cast hNat
  have hRow : ∀ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μJ p₃ * |K p₂ p₃| ≤ M_schur := by
    intro p₂ hp₂
    have hN2Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hp₂).2)
    have hPer : ∀ p₃ ∈ I_ne, μJ p₃ * |K p₂ p₃| ≤
        (M_α * (2 * (160000 : ℝ) * (320000 : ℝ) / (((n : ℝ) ^ 3) *
          ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)))) *
        ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
      intro p₃ hp₃
      have hN3Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hp₃).2)
      have hμJLe : μJ p₃ ≤ 160000 * (((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (stage_cell_velocity_le s' p₃.1) (by positivity)
      have hSymm : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ)) =
          ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
        rw [Finset.sum_congr rfl fun c₁ _ => hPairSymm _ _ _, Finset.sum_comm]
      have hM := mul_le_mul hμJLe (hBoundAbsK p₂ hp₂ p₃ hp₃) (abs_nonneg _) (by positivity)
      rw [hSymm] at hM
      refine le_trans hM (le_of_eq ?_)
      rw [← mul_assoc]
      refine congrArg (· * _) ?_
      field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne'] <;> ring
    calc ∑ p₃ ∈ I_ne, μJ p₃ * |K p₂ p₃|
        ≤ (M_α * (2 * (160000 : ℝ) * (320000 : ℝ) / (((n : ℝ) ^ 3) *
            ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)))) *
          ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
            (band3CollinearPairs RB2 w ((paperRefinedCellFinset R0 M_dir).biUnion (paperRefinedCellPts hn R0 M_dir))
              (I_ne.biUnion fun p₃ => microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
          refine le_trans (Finset.sum_le_sum hPer) ?_
          rw [← Finset.mul_sum]
          refine le_of_eq (congrArg _ ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm, band3CollinearPairs_biUnion RB2 w _ _ hDisjCells _ _ hDisjI]
      _ ≤ (M_α * (2 * (160000 : ℝ) * (320000 : ℝ) / (((n : ℝ) ^ 3) *
            ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)))) *
          (((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                Finset.sum_le_sum fun w _ => band3CollinearPairs_le_24_sq_log hn3 hRB2 w _ _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_schur := by dsimp only [M_schur]; field_simp [hnPos.ne', hN2Pos.ne']; ring
  have hCol : ∀ p₃ ∈ I_ne, ∑ p₂ ∈ I_ne, μI p₂ * |K p₂ p₃| ≤ M_schur := by
    intro p₃ hp₃
    have hN3Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hp₃).2)
    have hPer : ∀ p₂ ∈ I_ne, μI p₂ * |K p₂ p₃| ≤
        (M_α * (2 * (160000 : ℝ) * (320000 : ℝ) / (((n : ℝ) ^ 3) *
          ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)))) *
        ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
      intro p₂ hp₂
      have hN2Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hp₂).2)
      have hμILe : μI p₂ ≤ 160000 * (((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (stage_cell_velocity_le s p₂.1) (by positivity)
      have hM := mul_le_mul hμILe (hBoundAbsK p₂ hp₂ p₃ hp₃) (abs_nonneg _) (by positivity)
      rw [Finset.sum_comm] at hM
      refine le_trans hM (le_of_eq ?_)
      rw [← mul_assoc]
      refine congrArg (· * _) ?_
      field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne'] <;> ring
    calc ∑ p₂ ∈ I_ne, μI p₂ * |K p₂ p₃|
        ≤ (M_α * (2 * (160000 : ℝ) * (320000 : ℝ) / (((n : ℝ) ^ 3) *
            ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)))) *
          ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            (band3CollinearPairs RB2 v ((paperRefinedCellFinset R0 M_dir).biUnion (paperRefinedCellPts hn R0 M_dir))
              (I_ne.biUnion fun p₂ => microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
          refine le_trans (Finset.sum_le_sum hPer) ?_
          rw [← Finset.mul_sum]
          refine le_of_eq (congrArg _ ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm, band3CollinearPairs_biUnion RB2 v _ _ hDisjCells _ _ hDisjI]
      _ ≤ (M_α * (2 * (160000 : ℝ) * (320000 : ℝ) / (((n : ℝ) ^ 3) *
            ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)))) *
          (((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                Finset.sum_le_sum fun v _ => band3CollinearPairs_le_24_sq_log hn3 hRB2 v _ _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_schur := by dsimp only [M_schur]; field_simp [hnPos.ne', hN3Pos.ne']; ring
  -- 4. Apply `DEM.schur_test_L2` and bound the `L²` norms by `charEnergyStageInt`!
  have hSchur := schur_test_L2 I_ne I_ne μI μJ K x x
    (fun p _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity))
    (fun p _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity))
    hRow hCol
  have hL2Le : ∀ s0 : Fin 10594,
      (∑ p ∈ I_ne,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s0 p.1 *
          (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) * (x p) ^ 2) ≤
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s0) := by
    intro s0
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p : PaperRefinedCell R0 × (Fin m × Fin m) =>
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s0 p.1 *
          (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) * (x p) ^ 2)
      (Finset.filter_subset _ allFull)
      (fun p _ _ => mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (sq_nonneg _))) ?_
    have hSumAll : ∀ g : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ,
        (∑ p ∈ allFull, g p) =
          ∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, g (c, ij) := fun g => by
      dsimp only [allFull]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
    rw [hSumAll]
    unfold charEnergyStageInt
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ij _ => ?_
    have hRNN : 0 ≤ ∑ σ : Band1StateSig R0,
        (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ a isIm σ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hWNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s0 c *
        (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) :=
      mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)
    dsimp only [x]; nlinarith only [hRNN, hWNN]
  have hEsNN := charEnergyStageInt_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s)
  have hEs'NN := charEnergyStageInt_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s')
  have hMNN : 0 ≤ M_schur := by dsimp only [M_schur]; positivity
  rw [hFormEq]
  have hSqLe : (∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * x p₃) ^ 2 ≤
      (M_schur * Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s)) *
        Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s'))) ^ 2 := by
    have hRhsSq : (M_schur * Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s)) *
        Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s'))) ^ 2 =
        (M_schur * M_schur) * charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s) *
          charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s') := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hEsNN, Real.sq_sqrt hEs'NN]; ring
    rw [hRhsSq]
    have hSum1NN : 0 ≤ ∑ p₂ ∈ I_ne, μI p₂ * (x p₂) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (sq_nonneg _)
    have hSum2NN : 0 ≤ ∑ p₃ ∈ I_ne, μJ p₃ * (x p₃) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (sq_nonneg _)
    exact le_trans hSchur (mul_le_mul (mul_le_mul_of_nonneg_left (hL2Le s) (mul_nonneg hMNN hMNN)) (hL2Le s') hSum2NN (by positivity))
  rw [← sq_abs] at hSqLe
  have hRhsNN : 0 ≤ M_schur * Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s)) *
      Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st (a, isIm, s')) := by positivity
  nlinarith only [hSqLe, abs_nonneg (∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * x p₃), hRhsNN]

/-! ### 2. Exact Signed Band-3 Character Drift Decomposition (`egloBand3_char_drift_decomp_signed`) -/

/-- Exact signed interior coordinate-2 migration scalar `M_int(k; B₃, a, isIm)` (independent of `σ₃`!):
    multiplies `q_3(σ_3) = band1SigProbStep * qSl_k(B₃.cell)` inside `egloBand3_char_drift_decomp_signed`. -/
noncomputable def egloCharMigIntScalar {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B₃ : MicroSubCell R0 m) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  ∑ c₂ ∈ spec.A_cur k,
    let p2 := spec.pCell k c₂
    let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
      (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)))

set_option maxHeartbeats 1600000 in
/-- **EXACT SIGNED BAND-3 CHARACTER DRIFT DECOMPOSITION**:
    Identical algebra to `egloBand3_char_drift_decomp`, keeping the signed interior coordinate-2
    migration `egloCharMigIntScalar * q3` on the LHS so its minus sign enters `charEnergyStageInt`
    for discrete Blaschke–Petkantschin (`s = s'`) and Schur (`s < s'`), while leaving ONLY the
    boundary-sliver sum `bdySq(c₂)` plus Terms 1, 2, 3, 5, 6, 7 on the RHS! -/
theorem egloBand3_char_drift_decomp_signed
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) (hR0RB2 : R0 ≤ RB2) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1)) (_hkN : k.1 ≤ Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
      (pref (Fin.last k.1)))
    (hInvSt : StateInvariant k.1 (pref (Fin.last k.1)).toProcessState)
    (hNonempty : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      ((pref (Fin.last k.1)).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c₂).card ≠ 0)
    (hCover : ∀ p : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    {ε_area osc_alpha : ℝ} (_hε0 : 0 ≤ ε_area) (_hOsc0 : 0 ≤ osc_alpha)
    (hAreaAcc : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card ≠ 0 →
      0 < polyArea R0 M_dir c₂ ∧
      |polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ) - 1| ≤ ε_area)
    (B₃ : MicroSubCell R0 m) (hB3Ne : (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card ≠ 0)
    (σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hAlphaOsc : ∀ v v' : Fin n × Fin n,
      v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃ →
      v' ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃ →
      |concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v -
       concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v'| ≤ osc_alpha) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let S_v := stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃
    let N3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
    let QHat3 := egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let αAvg := (1 / N3) * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ))
    |(∑ v ∈ S_v, egloCharWeight D₀ a isIm v *
        (band3DelProb spec k.1 st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ)))) -
      egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 st B₃ a isIm * q3| ≤
      (∑ c₂ ∈ spec.A_cur k.1,
        let p2 := spec.pCell k.1 c₂
        let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
        let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
        let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
          ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm|) +
        (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            |∑ ij ∈ bdySq,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) +
        (p2 / N2) * (|DQC2| / Q2) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * |QHat3|) +
      ε_area * αAvg * |QHat3| +
      (S_v.card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
  intro hn spec st S_v N3 QHat3 q3 αAvg
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN3Pos : 0 < N3 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB3Ne)
  have hwt : ∀ v, |egloCharWeight (n := n) D₀ a isIm v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  let α : (Fin n × Fin n) → ℝ := fun v =>
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ))
  let u : PaperRefinedCell R0 → ℝ := unifiedStageCellVelGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1)
  let ρ : PaperRefinedCell R0 → ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset R0 M_dir := by
    intro c₂ hc₂
    change c₂ ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) R0 M_dir (certStageOfStep n k.1) at hc₂
    unfold unifiedStageActiveCellsGen at hc₂
    by_cases h1 : (certStageOfStep n k.1).1 < 10000
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp hc₂).1
  -- Step 1: `α` oscillation around `αAvg`:
  have hOscDiff : |∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)| ≤
      (S_v.card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc |∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)|
        ≤ ∑ v ∈ S_v, |egloCharWeight D₀ a isIm v * (α v - αAvg)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ S_v, (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvB : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
            rw [abs_mul]
            have hDiffAvg : |α v - αAvg| ≤ osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
              have hEq : α v - αAvg = (1 / N3) * ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v - α v') := by
                dsimp only [αAvg, α, N3]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
                field_simp [hN3Pos.ne']
              rw [hEq, abs_mul, abs_of_pos (one_div_pos.mpr hN3Pos)]
              calc (1 / N3) * |∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v - α v')|
                  ≤ (1 / N3) * ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, |α v - α v'| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hN3Pos).le
                _ ≤ (1 / N3) * ∑ _v' ∈ microSubCellPts hn R0 M_dir hm B₃, (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v' hv' => ?_) (one_div_pos.mpr hN3Pos).le
                    dsimp only [α]; rw [← sub_mul, abs_mul, abs_of_nonneg (div_nonneg hLogPos.le hnPos.le)]
                    exact mul_le_mul_of_nonneg_right (hAlphaOsc v v' hvB hv') (div_nonneg hLogPos.le hnPos.le)
                _ = osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [N3]; field_simp [hN3Pos.ne']
            exact le_trans (mul_le_mul (hwt v) hDiffAvg (abs_nonneg _) zero_le_one) (le_of_eq (one_mul _))
      _ = (S_v.card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 2: `R_ideal` vs `αAvg * QHat3` (area discrepancy):
  let R_ideal : ℝ := ∑ c₂ ∈ spec.A_cur k.1,
    (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
      (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3
  have hAlphaAvgEq : αAvg = ∑ c₂ ∈ spec.A_cur k.1,
      (1 / ((n : ℝ) ^ 3)) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 := by
    have hPerV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        α v = (1 / ((n : ℝ) ^ 3)) *
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := fun v _ => by
      dsimp only [α]
      rw [concreteAlphaDiscDerivGen_mul_log_div_eq _ _ _ _ (by omega : 2 ≤ n) R0 M_dir RB2 k.1 v]
      congr 1; refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => by rw [band3CollinearPairs_symm RB2 v]
    have hSumV : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v) =
        ∑ c₂ ∈ spec.A_cur k.1, (1 / ((n : ℝ) ^ 3)) *
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [Finset.sum_congr rfl hPerV, ← Finset.mul_sum, Finset.sum_comm]
      have hIn : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := fun c₂ _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₁ _ => by rw [← Finset.mul_sum]; rfl
      rw [Finset.sum_congr rfl hIn, Finset.mul_sum]
      symm
      refine Finset.sum_subset hActSub fun c₂ hcMem hcNot => ?_
      by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₂).card = 0
      · have hEmp := Finset.card_eq_zero.mp hC0
        have hB0 : ∀ c₁, egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := fun c₁ => by
          unfold egloBTrip; refine Finset.sum_eq_zero fun v _ => by unfold band3CollinearPairs; rw [hEmp, Finset.product_empty]; simp
        simp [hB0]
      · dsimp only [u]
        rw [unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ R0 M_dir (certStageOfStep n k.1) hcMem (hAreaAcc c₂ hcMem hC0).1 hcNot]; simp
    dsimp only [αAvg]; rw [hSumV, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hAreaDiff : |R_ideal - αAvg * QHat3| ≤ ε_area * αAvg * |QHat3| := by
    have hFactor : R_ideal - αAvg * QHat3 =
        (∑ c₂ ∈ spec.A_cur k.1,
          let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
          ((spec.pCell k.1 c₂ / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) -
           (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3)) * QHat3 := by
      dsimp only [R_ideal]; rw [hAlphaAvgEq, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hFactor, abs_mul]
    have hInnerLe : |∑ c₂ ∈ spec.A_cur k.1,
          let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
          ((spec.pCell k.1 c₂ / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) -
           (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3)| ≤ ε_area * αAvg := by
      rw [hAlphaAvgEq, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₂ hc₂ => ?_)
      have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 =>
        hNonempty c₂ hc₂ (by change (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card = 0; rw [Finset.card_eq_zero.mp h0]; simp)
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      have hAcc := hAreaAcc c₂ (hActSub hc₂) hC2Ne
      have hp2Eq : spec.pCell k.1 c₂ = u c₂ * polyArea R0 M_dir c₂ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir (certStageOfStep n k.1) hc₂
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let W : ℝ := (1 / ((n : ℝ) ^ 3)) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3
      have hWNN : 0 ≤ W := by
        dsimp only [W]
        have huNN := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂
        have hSumNN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
          Finset.sum_nonneg fun c₁ _ => by
            have := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁
            have := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃; positivity
        positivity
      have hTermEq : (spec.pCell k.1 c₂ / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) =
          (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2) * W := by
        have hSumT3 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) =
            (1 / ((n : ℝ) * N3)) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ => ?_
          unfold egloT3; rw [ite_eq_right_iff.mpr fun h => absurd h hN3Pos.ne']; ring
        have hSumW : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) =
            u c₂ * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hp2Eq, hSumT3]; dsimp only [W]; rw [hSumW]; field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne']
      change |(spec.pCell k.1 c₂ / N2) * _ - W| ≤ ε_area * W
      rw [hTermEq, show (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2) * W - W =
          (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2 - 1) * W by ring, abs_mul, abs_of_nonneg hWNN]
      exact mul_le_mul_of_nonneg_right hAcc.2 hWNN
    exact le_trans (mul_le_mul_of_nonneg_right hInnerLe (abs_nonneg _)) (le_of_eq (by ring))
  -- Step 3: Exact cancellation keeping `egloCharMigIntScalar * q3` on the LHS!
  have hMainDiff : |(∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) -
        egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 st B₃ a isIm * q3 - R_ideal| ≤
      ∑ c₂ ∈ spec.A_cur k.1,
        let p2 := spec.pCell k.1 c₂
        let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
        let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
        let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
          ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm|) +
        (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) *
            |∑ ij ∈ bdySq,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) +
        (p2 / N2) * (|DQC2| / Q2) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * |QHat3| := by
    rw [sum_egloSHat_eq_weightedBand3DelProb_sub_self (k := k.1) hn R0 M_dir RB2 D₀ hR0RB2 hm C0 uMax eta1
          st hInv1 hInvSt hNonempty hCover B₃ σ₃ a isIm]
    unfold egloCharMigIntScalar
    dsimp only [R_ideal]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₂ hc₂ => ?_)
    have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
    have hQ2Ne : (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := hNonempty c₂ hc₂
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ2Ne)
    have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 => hQ2Ne (by rw [Finset.card_eq_zero.mp h0]; simp)
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    let p2 := spec.pCell k.1 c₂
    let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
    let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
    let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
    let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
      ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
    have hSumQ2 : (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) = qHat2 := by
      rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod k.1 c₂]; rfl
    have hQ2Decomp : Q2 = N2 * qHat2 + DQC2 :=
      macroOpenCard_eq_qRef_add_sum_deltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st c₂
    have hqHat2NN : 0 ≤ qHat2 := mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le
    have hq3NN : 0 ≤ q3 := mul_nonneg (band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := k.1) B₃.cell σ₃).1 (Real.exp_pos _).le
    -- Split `∑ ij : Fin m × Fin m` into `fullMicroSquares c₂` + `bdySq`:
    have hSplitIJ : ∀ c₁ : PaperRefinedCell R0,
        (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) =
        (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) +
        (∑ ij ∈ bdySq, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) := fun c₁ => by
      have hDisj : Disjoint (fullMicroSquares hn R0 M_dir hm c₂) bdySq := by
        rw [Finset.disjoint_left]; intro ij h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.sum_union hDisj]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hNot => ?_
      have hNotFull : ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂) :=
        fun h => hNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hEmp : microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]; intro hNE
        exact hNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩, hNotFull⟩))
      have hQ0 : ∀ σ₂, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm = 0 := fun σ₂ => by
        unfold egloQHat stateLabeledOpenSet; rw [hEmp]; simp
      simp [hQ0]
    let selfSumHat := ∑ v ∈ S_v, egloCharWeight D₀ a isIm v *
      if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0
    have hSelfHatLe : |selfSumHat| ≤ ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
      have hCardEq : ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) =
          ∑ v ∈ S_v, if v ∈ paperRefinedCellPts hn R0 M_dir c₂ then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast congrArg Finset.card (by ext v; simp only [Finset.mem_inter, Finset.mem_filter])
      rw [hCardEq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
      split_ifs with h1 h2
      · rw [mul_one]; exact hwt v
      · exfalso; exact h2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
      · rw [mul_zero, abs_zero]; norm_num
      · rw [mul_zero, abs_zero]
    have hSumTSHat : ∀ c₁ : PaperRefinedCell R0,
        (∑ σ₂ : Band1StateSig R0, egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) =
        egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3 +
        (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2) +
        (ρ c₁ / (n : ℝ)) *
          ((∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3) +
        (ρ c₁ / (n : ℝ)) *
          ((∑ ij ∈ bdySq,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3) := fun c₁ => by
      unfold egloTSHat
      dsimp only
      change (∑ σ₂ : Band1StateSig R0,
        (egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm *
          (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3 +
         (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 *
          (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2)) +
         (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3))) = _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ σ₂ : Band1StateSig R0,
            egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm *
              (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3) =
          egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hSumQ2]
      have h2 : (∑ σ₂ : Band1StateSig R0,
            (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 *
              (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2))) =
          (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hSumQ2]
      have h3 : (∑ σ₂ : Band1StateSig R0,
            (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3)) =
          (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_comm]
        exact congrArg ((ρ c₁ / (n : ℝ)) * ·)
          (congrArg (· * q3) (Finset.sum_congr rfl fun ij _ => (Finset.mul_sum _ _ _).symm))
      rw [h1, h2, h3, hSplitIJ c₁]; ring
    have hCancel :
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) -
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
          (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm))) * q3 -
        (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 =
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * ((∑ ij ∈ bdySq,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3)) -
        (p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 := by
      simp_rw [hSumTSHat, Finset.sum_add_distrib]
      have hMid : (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2)) -
          (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 =
          -((p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3) := by
        have hF1 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2)) =
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * (QHat3 * qHat2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hF1]
        have hAlg : (p2 / Q2) * (QHat3 * qHat2) - (p2 / N2) * QHat3 = -((p2 / N2) * (DQC2 / Q2) * QHat3) := by
          have hSub : Q2 - N2 * qHat2 = DQC2 := by linarith only [hQ2Decomp]
          have hQ2Ne : Q2 ≠ 0 := hQ2Pos.ne'
          have hN2Ne : N2 ≠ 0 := hN2Pos.ne'
          apply mul_right_cancel₀ (mul_ne_zero hQ2Ne hN2Ne)
          calc ((p2 / Q2) * (QHat3 * qHat2) - (p2 / N2) * QHat3) * (Q2 * N2)
              = (p2 / Q2 * Q2) * (QHat3 * qHat2 * N2) - (p2 / N2 * N2) * (QHat3 * Q2) := by ring
            _ = p2 * (QHat3 * qHat2 * N2) - p2 * (QHat3 * Q2) := by
                rw [div_mul_cancel₀ _ hQ2Ne, div_mul_cancel₀ _ hN2Ne]
            _ = -(p2 * (Q2 - N2 * qHat2) * QHat3) := by ring
            _ = -((p2 / N2 * N2) * (DQC2 / Q2 * Q2) * QHat3) := by
                rw [hSub, div_mul_cancel₀ _ hN2Ne, div_mul_cancel₀ _ hQ2Ne]
            _ = -((p2 / N2) * (DQC2 / Q2) * QHat3) * (Q2 * N2) := by ring
        have := congrArg ((∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * ·) hAlg
        linarith only [this]
      have hMigCancel : (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * ((∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3)) =
          (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
            (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm))) * q3 := by
        rw [mul_assoc (p2 / Q2) _ q3, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith only [hMid, hMigCancel]
    have hSplitS : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm) =
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) := by
      simp_rw [Finset.sum_sub_distrib]; ring
    change |(p2 / Q2) * (selfSumHat + ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm) -
      (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
        (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm))) * q3 -
      (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3| ≤ _
    rw [hSplitS]
    have hRearr : (p2 / Q2) * (selfSumHat +
          ((∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
             egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
           ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) -
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
          (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm))) * q3 -
        (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 =
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
        (p2 / Q2) * selfSumHat +
        ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) -
         (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
            (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm))) * q3 -
         (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3) := by ring
    rw [hRearr, hCancel]
    have hB1 : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm))| ≤
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm|) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      exact mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (div_nonneg hp2NN hQ2Pos.le)
    have hB2 : |(p2 / Q2) * selfSumHat| ≤ (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      exact mul_le_mul_of_nonneg_left hSelfHatLe (div_nonneg hp2NN hQ2Pos.le)
    have hB3 : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3)| ≤
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun c₁ _ => by rw [abs_mul, abs_mul, abs_of_nonneg hqHat2NN, abs_of_nonneg hq3NN]))
        (div_nonneg hp2NN hQ2Pos.le)
    have hB4 : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * ((∑ ij ∈ bdySq,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3))| ≤
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * |∑ ij ∈ bdySq,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ => ?_))
        (div_nonneg hp2NN hQ2Pos.le)
      have hρNN := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hρNN hnPos.le), abs_of_nonneg hq3NN, mul_assoc]
    have hB5 : |(p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3| ≤
        (p2 / N2) * (|DQC2| / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * |QHat3| := by
      have hT3SumNN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
        Finset.sum_nonneg fun c₁ _ => mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le)
          (egloT3_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃)
      rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (a := p2 / N2) (div_nonneg hp2NN hN2Pos.le),
          abs_div, abs_of_pos (a := Q2) hQ2Pos, abs_of_nonneg hT3SumNN]
    have hTri := fun (x y z w t : ℝ) =>
      calc |x + y + (z + w - t)| ≤ |x + y| + |z + w - t| := abs_add_le _ _
        _ ≤ (|x| + |y|) + (|z + w| + |t|) := add_le_add (abs_add_le _ _) (abs_sub _ _)
        _ ≤ |x| + |y| + |z| + |w| + |t| := by linarith only [abs_add_le z w]
    exact le_trans (hTri _ _ _ _ _) (by linarith only [hB1, hB2, hB3, hB4, hB5])
  -- Step 4: Combine Steps 1–3 via triangle inequality!
  have hDecomp :
      (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (band3DelProb spec k.1 st v - α v)) -
        egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 st B₃ a isIm * q3 =
      ((∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) -
        egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 st B₃ a isIm * q3 - R_ideal) +
      (R_ideal - αAvg * QHat3) -
      (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)) := by
    have h1 : (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (band3DelProb spec k.1 st v - α v)) =
        (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) -
        (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * α v) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)) =
        (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * α v) - αAvg * QHat3 := by
      have hQ : αAvg * QHat3 = ∑ v ∈ S_v, egloCharWeight D₀ a isIm v * αAvg := by
        dsimp only [QHat3]; unfold egloQHat; change αAvg * ∑ v ∈ S_v, _ = _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hQ, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith only [h1, h2]
  change |(∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (band3DelProb spec k.1 st v - α v)) -
      egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 st B₃ a isIm * q3| ≤ _
  rw [hDecomp]
  exact le_trans (le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl))
    (add_le_add (add_le_add hMainDiff hAreaDiff) hOscDiff)

/-! ### 3. Initial Bound, `PhiStage` Barrier Growth, & Multi-Stage Extraction -/

/-- Exact `2.4 * p.c0 * (ln n / n)` step-growth lower bound on `(PhiStage ... (egloEClock j ^ (6/5)) s')²`! -/
theorem phiStage_sq_step_lower (p : ScheduleBase) {n : ℕ} (hn : 1 < n)
    {C_M C_fl C_rho c_S c_Q L : ℝ} (j s' : ℕ) :
    let Φj := PhiStage p.c0 C_M C_fl C_rho c_S c_Q L ((egloEClock p n j) ^ ((6 : ℝ) / 5)) s'
    let Φj1 := PhiStage p.c0 C_M C_fl C_rho c_S c_Q L ((egloEClock p n (j + 1)) ^ ((6 : ℝ) / 5)) s'
    (2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 ≤ Φj1 ^ 2 - Φj ^ 2 := by
  intro Φj Φj1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hStep : egloEClock p n (j + 1) = egloEClock p n j * Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
    unfold egloEClock eClock egloPsiStep
    rw [← Real.exp_add]; congr 1; push_cast; field_simp [hnPos.ne']; ring
  have hPow : ((egloEClock p n (j + 1)) ^ ((6 : ℝ) / 5)) ^ 2 =
      ((egloEClock p n j) ^ ((6 : ℝ) / 5)) ^ 2 *
        Real.exp ((2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
    rw [hStep, Real.mul_rpow (egloEClock_pos p n j).le (Real.exp_pos _).le, mul_pow,
        ← Real.exp_mul, ← Real.exp_nat_mul]
    congr 2; norm_num; ring
  have hPhiEq : Φj1 ^ 2 = Φj ^ 2 * Real.exp ((2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
    dsimp only [Φj, Φj1]; unfold PhiStage
    rw [mul_pow, mul_pow, hPow]; ring
  have hExpGe : 1 + (2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ≤
      Real.exp ((2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
    linarith [Real.add_one_le_exp ((2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)))]
  rw [hPhiEq]
  have hM := mul_le_mul_of_nonneg_left hExpGe (sq_nonneg Φj)
  linarith only [hM]

/-- Exact `k = 0` initial character energy bound via `microSubCell_char_re_im_le`:
    at `initFullState`, `charResidualR = 0` identically and `|charTotalW| ≤ C_init(D₀) * m / n`,
    so `charEnergyStageInt ... 0 initFullState idx ≤ 160000 * (C_init(D₀) * m / n)²`! -/
theorem charEnergyStageInt_init_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    (hM : 0 < M_dir) (hD₀ : 0 < D₀) {m : ℕ} (hm : 0 < m) (hMLeN : m ≤ n)
    (C0 uMax eta1 : ℝ) (idx : CharEnergyIdx D₀) :
    let K_ch : ℝ := ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * 3) : ℕ) : ℝ)
    charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0
      (initFullState n (PaperBand1LineIdx n R0)) idx ≤
      (160000 : ℝ) * (4 * K_ch * ((m : ℝ) / (n : ℝ))) ^ 2 := by
  intro K_ch
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDivPos : 1 ≤ n / m := Nat.div_pos hMLeN hm
  let st0 := initFullState n (PaperBand1LineIdx n R0)
  have hSig0 : ∀ v : Fin n × Fin n, siteStateSig st0 v = fun _ => false := fun v => by
    funext d; unfold siteStateSig st0 initFullState; simp
  have hQSl0 : ∀ c, concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := fun c => by
    unfold concreteQSlHatGen concreteAlphaTotGen; simp
  have hBetaProb0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0),
      band1SigProbStep M_dir n 0 c σ = if σ = fun _ => false then 1 else 0 := fun c σ => by
    have h := band1SigProbStepGen_zero (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n c σ
    simpa [band1SigProbStep] using h
  have hBetaTot0 : ∀ (c : PaperRefinedCell R0), charBetaTot M_dir n 0 c = 1 := fun c => by
    unfold charBetaTot
    rw [← sum_band1SigProbStep_eq_prod 0 c]
    simp [hBetaProb0]
  have hY0 : ∀ B σ, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 B idx.1 idx.2.1 σ =
      if σ = fun _ => false then
        if (microSubCellPts hn R0 M_dir hm B).card = 0 then 0
        else (∑ v ∈ microSubCellPts hn R0 M_dir hm B, egloCharWeight D₀ idx.1 idx.2.1 v) /
          ((microSubCellPts hn R0 M_dir hm B).card : ℝ)
      else 0 := fun B σ => by
    unfold charYVec egloQHat stateLabeledOpenSet
    dsimp only
    rw [hQSl0, mul_one]
    have hOpen0 : st0.openSet = Finset.univ := rfl
    rw [hOpen0, Finset.univ_inter]
    by_cases hσ : σ = fun _ => false
    · rw [if_pos hσ]
      have hFilt : (microSubCellPts hn R0 M_dir hm B).filter (fun v => siteStateSig st0 v = σ) =
          microSubCellPts hn R0 M_dir hm B :=
        Finset.filter_true_of_mem fun v _ => by rw [hSig0 v, hσ]
      rw [hFilt]
    · rw [if_neg hσ]
      have hEmp : (microSubCellPts hn R0 M_dir hm B).filter (fun v => siteStateSig st0 v = σ) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun v _ => by rw [hSig0 v]; exact Ne.symm hσ
      rw [hEmp, Finset.sum_empty]; split_ifs <;> simp
  have hR0 : ∀ B σ, charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 B idx.1 idx.2.1 σ = 0 := fun B σ => by
    unfold charResidualR charTotalW
    rw [hBetaTot0, div_one, hBetaProb0]
    have hSumY : (∑ τ : Band1StateSig R0, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 B idx.1 idx.2.1 τ) =
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 B idx.1 idx.2.1 (fun _ => false) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · intro τ _ hNe; rw [hY0]; exact if_neg hNe
      · intro hNot; exact absurd (Finset.mem_univ _) hNot
    rw [hSumY, hY0]
    by_cases hσ : σ = fun _ => false <;> simp [hσ, hY0]
  have hWLe : ∀ c ∈ paperRefinedCellFinset R0 M_dir, ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1| ≤
        4 * K_ch * ((m : ℝ) / (n : ℝ)) := by
    intro c _ ij hij
    unfold charTotalW; rw [hBetaTot0, div_one]
    have hSumY : (∑ τ : Band1StateSig R0, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 τ) =
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 (fun _ => false) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · intro τ _ hNe; rw [hY0]; exact if_neg hNe
      · intro hNot; exact absurd (Finset.mem_univ _) hNot
    rw [hSumY, hY0, if_pos rfl]
    -- Since `ij ∈ fullMicroSquares c`, `N_B = |microSquarePts ij| ≥ (n / m)² ≥ 1`!
    have hSqEq := microSubCellPts_eq_square_of_mem_full hn R0 M_dir hm hij
    have hSqLo : (n / m) ^ 2 ≤ (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card := by
      rw [hSqEq]; exact (microSquarePts_card_bounds hn hm ij.1 ij.2).1
    have hNe : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 := by nlinarith only [hDivPos, hSqLo]
    rw [if_neg hNe, abs_div,
      abs_of_pos (a := ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe))]
    have hChar := microSubCell_char_re_im_le hn R0 hM hm ⟨c, ij.1, ij.2⟩ hD₀
      ((idx.1.1.1 : ℤ), (idx.1.1.2 : ℤ)) (nonTrivCharIdx_not_dvd idx.1)
    have hNum : |∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩, egloCharWeight D₀ idx.1 idx.2.1 v| ≤
        2 * K_ch * ((n / m : ℕ) : ℝ) := by
      have hCore : |∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩, egloCharWeight D₀ idx.1 idx.2.1 v| ≤
          ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
            ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) := by
        unfold egloCharWeight
        cases hIm : idx.2.1
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hChar.1
        · simp only [↓reduceIte]; exact hChar.2
      have hStepNat : (n / m + 1) / D₀ + 2 ≤ 6 * (n / m) := by
        have h1 : (n / m + 1) / D₀ ≤ n / m + 1 := Nat.div_le_self _ _
        omega
      have hMulNat : D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
            ((n / m + 1) / D₀ + 2)) ≤
          2 * (D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * 3)) * (n / m) := by
        have hEq : 2 * (D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * 3)) * (n / m) =
            D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * (6 * (n / m))) := by ring
        rw [hEq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hStepNat)
      exact le_trans hCore (by dsimp only [K_ch]; exact_mod_cast hMulNat)
    have hDenPos : (0 : ℝ) < ((n / m : ℕ) : ℝ) := Nat.cast_pos.mpr hDivPos
    have hDenLe : ((n / m : ℕ) : ℝ) ^ 2 ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      exact_mod_cast hSqLo
    have hInvNM : 1 / ((n / m : ℕ) : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) := by
      have hNat : n ≤ 2 * (m * (n / m)) := by
        have hMod := Nat.div_add_mod n m
        have hLt := Nat.mod_lt n hm
        have h1 : m ≤ m * (n / m) := Nat.le_mul_of_pos_right m hDivPos
        omega
      have hR : (n : ℝ) ≤ 2 * ((m : ℝ) * ((n / m : ℕ) : ℝ)) := by exact_mod_cast hNat
      rw [div_le_iff₀ hDenPos]
      have hM := div_le_div_of_nonneg_right hR hnPos.le
      have hEq1 : (n : ℝ) / (n : ℝ) = 1 := div_self hnPos.ne'
      linarith only [hM, hEq1,
        show 2 * ((m : ℝ) * ((n / m : ℕ) : ℝ)) / (n : ℝ) = 2 * ((m : ℝ) / (n : ℝ)) * ((n / m : ℕ) : ℝ) by ring]
    calc _ ≤ (2 * K_ch * ((n / m : ℕ) : ℝ)) / (((n / m : ℕ) : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) hNum (sq_pos_of_pos hDenPos) hDenLe
      _ = 2 * K_ch * (1 / ((n / m : ℕ) : ℝ)) := by field_simp [hDenPos.ne']
      _ ≤ 2 * K_ch * (2 * ((m : ℝ) / (n : ℝ))) := mul_le_mul_of_nonneg_left hInvNM (by positivity)
      _ = 4 * K_ch * ((m : ℝ) / (n : ℝ)) := by ring
  -- Sum over all `(c, ij)` (total `∑ c, ∑ ij ∈ full(c), N_B / n² ≤ 1` since full subcells are pairwise disjoint!):
  have hDisjCells : ((paperRefinedCellFinset R0 M_dir : Finset (PaperRefinedCell R0)) : Set _).PairwiseDisjoint
      (fun c => (fullMicroSquares hn R0 M_dir hm c).biUnion fun ij => microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) := by
    intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨ij₁, _, hu1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨ij₂, _, hu2⟩
    exact hNe (((Finset.mem_filter.mp ((mem_microSubCellPts_iff hn R0 M_dir hm _ u).mp hu1).1).2).symm.trans
      (Finset.mem_filter.mp ((mem_microSubCellPts_iff hn R0 M_dir hm _ u).mp hu2).1).2)
  have hTotalMass : (∑ c ∈ paperRefinedCellFinset R0 M_dir,
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2))) ≤ 1 := by
    have hNat : ∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≤ n ^ 2 := by
      have hIn : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card =
          ((fullMicroSquares hn R0 M_dir hm c).biUnion fun ij => microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card := fun c _ =>
        (Finset.card_biUnion fun ij₁ _ ij₂ _ hNe => fullMicroSquares_disjoint_pts hn R0 M_dir hm (fun h => hNe (congrArg Prod.snd h))).symm
      rw [Finset.sum_congr rfl hIn, ← Finset.card_biUnion hDisjCells]
      calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n ^ 2 := by simp [sq]
    have hR : (∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hNat
    calc _ = (∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
              ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) / ((n : ℝ) ^ 2) := by
            simp_rw [← Finset.sum_div]
      _ ≤ ((n : ℝ) ^ 2) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right hR (sq_nonneg _)
      _ = 1 := div_self (sq_pos_of_pos hnPos).ne'
  dsimp only [st0] at hR0 hWLe
  unfold charEnergyStageInt
  calc _ ≤ ∑ c ∈ paperRefinedCellFinset R0 M_dir, (160000 : ℝ) *
            ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
              (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                (4 * K_ch * ((m : ℝ) / (n : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun c hc => ?_
          refine mul_le_mul (stage_cell_velocity_le idx.2.2 c) ?_
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (by norm_num)
          refine Finset.sum_le_sum fun ij hij => ?_
          simp only [hR0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hWLe c hc ij hij) 2
    _ = (160000 : ℝ) * (4 * K_ch * ((m : ℝ) / (n : ℝ))) ^ 2 *
          (∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by ring
    _ ≤ (160000 : ℝ) * (4 * K_ch * ((m : ℝ) / (n : ℝ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hTotalMass (by positivity)
    _ = _ := mul_one _

/-- Multi-stage extraction from `¬ ruleStkCharIntActual`: controls `charEnergyStageInt` for EVERY
    stage `s' : Fin 10594` with `(certStageOfStep n k.1).1 ≤ s'.1` (needed for BOTH `s = s'` AND `s < s'`)! -/
theorem charEnergyStageInt_le_of_not_ruleStkCharIntActual_ge
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (lam_ch : ℝ)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInit : pref 0 = initFullState n (PaperBand1LineIdx n R0))
    (hNotChar : ¬ ruleStkCharIntActual hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref lam_ch k pref)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (hsLe : (certStageOfStep n k.1).1 ≤ s'.1)
    (hInitEnergy :
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0
        (initFullState n (PaperBand1LineIdx n R0)) (a, isIm, s') ≤
      PhiSq_ref (a, isIm, s') 0) :
    charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1
      (pref (Fin.last k.1)) (a, isIm, s') ≤
      PhiSq_ref (a, isIm, s') k.1 + lam_ch := by
  let idx : CharEnergyIdx D₀ := (a, isIm, s')
  have hLt : charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref < lam_ch := by
    by_contra hGe; push Not at hGe; exact hNotChar ⟨idx, hGe⟩
  let g : ℕ → ℝ := fun t =>
    if ht : t ≤ k.1 then
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pref ⟨t, Nat.lt_succ_of_le ht⟩) idx - PhiSq_ref idx t
    else 0
  have hTele : charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref = g k.1 - g 0 := by
    unfold charEnergyIntBarrierProc retiredFrozenPrefProc
    have hEach : ∀ i : Fin k.1,
        (if 0 ≤ i.1 ∧ ¬ ∃ m' : Fin (i.1 + 2),
            charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
              ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
              (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) then
          (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (i.1 + 1)
              (restrictPref pref (m := i.1 + 1) i.2 (Fin.last (i.1 + 1))) idx - PhiSq_ref idx (i.1 + 1)) -
          (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 i.1
              (restrictPref pref (m := i.1) i.2.le (Fin.last i.1)) idx - PhiSq_ref idx i.1)
        else 0) = g (i.1 + 1) - g i.1 := by
      intro i
      have hNotRet : ¬ ∃ m' : Fin (i.1 + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) := by
        rintro ⟨m', hm'⟩
        unfold charEnergyRetireRule at hm'
        have hmLe : m'.1 ≤ k.1 := by have := m'.2; have := i.2; omega
        have hMono := certStageOfStep_mono n hmLe
        dsimp only [idx] at hm'; omega
      rw [if_pos ⟨Nat.zero_le _, hNotRet⟩]
      dsimp only [g]; rw [dif_pos (Nat.succ_le_of_lt i.2), dif_pos i.2.le]; rfl
    rw [Finset.sum_congr rfl fun i _ => hEach i, Fin.sum_univ_eq_sum_range (fun t => g (t + 1) - g t) k.1]
    exact Finset.sum_range_sub g k.1
  have hgK : g k.1 = charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx - PhiSq_ref idx k.1 := by
    dsimp only [g]; rw [dif_pos le_rfl]; rfl
  have hg0 : g 0 ≤ 0 := by
    dsimp only [g]; rw [dif_pos (Nat.zero_le _)]
    have hEq0 : pref ⟨0, Nat.zero_lt_succ k.1⟩ = initFullState n (PaperBand1LineIdx n R0) := hInit
    rw [hEq0]; linarith only [hInitEnergy]
  rw [hTele, hgK] at hLt; linarith only [hLt, hg0]

end NoThreeInLine.Closure
