import Mathlib.Tactic.FinCases
import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 2800000

/-! ### 6. Section 6.2 Sharp `m_micro / RB2` Jump Caps, `stkBadThinStep` Tail & Conditional Quadratic Variation -/

private lemma stkDrift_slots {R0 M m D : ℕ} (T : Band3PathTemplateRes R0 M m D 1) :
    T.nonRootPlacedSlots = (if T.midPlaced 0 then {1} else ∅ : Finset (Fin 3)) ∧
    T.nonRootOpenSlots = (if T.midPlaced 0 then {2} else {1,2} : Finset (Fin 3)) := by
  have hm : T.isPlaced (1 : Fin 3) = T.midPlaced 0 := T.isPlaced_midSlot (0 : Fin 1)
  have he : T.isPlaced (2 : Fin 3) = false := T.isPlaced_spineSlot (Fin.last 1)
  cases h : T.midPlaced 0 <;> constructor <;> ext i <;> fin_cases i <;>
    simp [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.nonRootOpenSlots,
      Band3PathTemplateRes.placedSlots, Band3PathTemplateRes.openSlots, hm, he, h]

/-- Helper: uniform upper bound on `stkResVScale (stkResTail1 r hLen y) j` for any `IsGoodStkIdx r` and `y`. -/
lemma stkResTail1_vScale_le {n M_dir RB2 m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLen : 1 ≤ r.len.1) (hGood : IsGoodStkIdx r) (y : Fin n × Fin n) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let last_j : Fin (r.len.1 + 1) := ⟨r.len.1, by omega⟩
    let tailFac : ℝ := (if r.template.midPlaced last_j = true then (1 : ℝ) / (n : ℝ) else 1) *
      (if r.template.midPlaced last_j = false then concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
      concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
    stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) j ≤
      25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
  intro p hn last_j tailFac
  let U := stkResTail1 r hLen y
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm U
  simp only [U, stkResTail1, StkResIdx.pathLen, zero_add, pow_one] at hCard
  have hEnv : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk U ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
    rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk U rfl]
    unfold stkResGeoFloor; simp only [U, stkResTail1, StkResIdx.pathLen, zero_add, pow_zero, mul_one, pow_one]
    have hnot : ∀ i : Fin (2 * r.pathLen + 1), 3 ≤ i.val → (r.template.region i).1.isRight = false := by
      intro i hi
      have hl := (hGood.1 i hi).1
      generalize (r.template.region i).1 = x at *
      cases x
      · rfl
      · cases hl
    have hNotR1 := hnot ⟨2 * r.len.val + 1, by unfold StkResIdx.pathLen; omega⟩
      (by dsimp; omega)
    have hNotR2 := hnot ⟨2 * r.len.val + 2, by unfold StkResIdx.pathLen; omega⟩
      (by dsimp; omega)

    simp [hNotR1, hNotR2]
  have hProdEq : (∏ _i ∈ U.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ U.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (U.template.region i))) = tailFac := by
    let T : Band3PathTemplateRes p.R0 M_dir m_micro D₀ 1 := U.template
    have hT : T.midPlaced 0 = r.template.midPlaced last_j := rfl
    obtain ⟨hP,hO⟩ := stkDrift_slots T
    rw [hT] at hP hO
    dsimp only [T,U] at hP hO
    erw [hP,hO]
    dsimp only [tailFac]
    cases hM : r.template.midPlaced last_j
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_empty, one_mul]
      erw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
      <;> rfl
    · simp only [Bool.true_eq_false, ↓reduceIte, Finset.prod_singleton, mul_one]
      <;> rfl

  have hTF0 : 0 ≤ tailFac := by
    dsimp [tailFac]; refine mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> [exact (Real.exp_pos _).le; norm_num])) (Real.exp_pos _).le
  unfold stkResVScale; rw [mul_assoc, hProdEq]
  apply mul_le_mul_of_nonneg_right _ hTF0
  linarith only [hCard, hEnv]

end NoThreeInLine.Closure
