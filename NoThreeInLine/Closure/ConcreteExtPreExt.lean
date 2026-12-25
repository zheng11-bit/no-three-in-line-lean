import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.DyadicPreExt
import NoThreeInLine.Closure.ConcreteExtPreExtCore
import NoThreeInLine.Closure.ConcreteStkFullWiring
import NoThreeInLine.Closure.ConcreteGloRSTailCommon

/-!
# Concrete Pre-Extension Rules: Unpinned Path Bridges & Local Forest Patterns (`ConcreteExtPreExt`)

Instantiates the general `m`-vertex inductive Theorem 3.9 engine (`ConcreteExtPreExtCore`) on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` for the three concrete
pre-extension families powering `ConcreteConSeqDischarge`, `ConcreteConFinalDischarge`, and
`ConcreteStkFinalDischarge` (**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms**):

1. **Unpinned Simple-Path Bridge (`ruleExtUnpinnedPathBridge`, Corollary 3.4 / `cor:unpinned-path-ext`)**:
   For all `ℓ ∈ [p.Lblk, p.Mstk]`, distinct endpoints `x₀ ≠ x_ℓ`, placement mask `midPlaced : Fin ℓ → Bool`,
   and live refined cells `cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell`:
   bounds realized `ℓ`-triple Band-3 paths between `x₀` and `x_ℓ` by `n^{0.005 * certEps0} * bridgeBaseScale`.
   Proved cleanly via junction-unpinned segment induction (`card_seg_paths_le`, using `Geometry.lem_four_cycle`,
   `Geometry.lem_cone_sum`, `band3CollinearPairs_le_24_sq_log`, and `card_primLine_inter_ne_le_one`)
   coupled with `DyadicPreExt.cor_unpinned_path_bridge_exponent`!
2. **Cone-Closing (`ruleExtConeClosing`, `m = 2`)**:
   For fixed off-line root `a ∉ L = primLinePts p₁ p₂`, placement mask `isPl : Fin 2 → Bool`, and live
   cells `c₀, c₁`: bounds pairs `(w₀, w₁)` with `w₀ ∈ L ∩ cellPts c₀`, `w₁ ∈ cellPts c₁`,
   `Collinear a w₀ w₁`, `RB2 < r_∞(a, w₀)` by `n^{0.005 * certEps0} * coneBaseScale`.
3. **4-Cycle & Closed-Pendant Bridge (`ruleExtFourCycleBridge`, `m = 3`)**:
   For fixed `a ≠ b`, placement mask `midPlaced : Fin 2 → Bool`, and live cells `c₀, c₁, c₂`:
   bounds triples `(u₁, z₁, u₂)` with `z₁ ∉ L(a, b)`, `Collinear a u₁ z₁`, `Collinear b u₂ z₁`,
   `RB2 < r_∞(a, z₁)`, `RB2 < r_∞(b, z₁)` by `n^{0.005 * certEps0} * fourCycleBaseScale`.
4. **Discharged Composite Rule (`ruleExtPreExtActual`)**:
   Exports `concretePaperSpecFull_extPreExtActual_tail_discharged` (`extPreExtActualTailBound → 0`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Elementary Lattice-Line, Cone, 4-Cycle, and Segment-Induction Geometry -/

lemma rInfVec_le_rEuclid (v : ℤ × ℤ) : (rInfVec v : ℝ) ≤ rEuclid v := by
  unfold rInfVec rEuclid normSq
  rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
  have hNat : max v.1.natAbs v.2.natAbs ^ 2 ≤ v.1.natAbs ^ 2 + v.2.natAbs ^ 2 := by
    rcases le_total v.1.natAbs v.2.natAbs with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  exact_mod_cast hNat

lemma rInfVec_primVec_le_rPair (u v : Fin n × Fin n) :
    (rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) : ℝ) ≤
      rPair (Process.toZ u) (Process.toZ v) :=
  rInfVec_le_rEuclid _

lemma collinear_symm_123 {a b c : ℤ × ℤ} (h : Collinear a b c) :
    Collinear b a c ∧ Collinear a c b ∧ Collinear c b a ∧ Collinear b c a ∧ Collinear c a b := by
  unfold Collinear at h ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma collinear_trans_of_ne {a b c d : ℤ × ℤ} (hab : a ≠ b)
    (h1 : Collinear a b c) (h2 : Collinear a b d) : Collinear a c d := by
  unfold Collinear at h1 h2 ⊢
  by_cases hx : b.1 - a.1 ≠ 0
  · have hMul : (b.1 - a.1) * ((c.1 - a.1) * (d.2 - a.2) - (c.2 - a.2) * (d.1 - a.1)) = 0 := by
      calc (b.1 - a.1) * ((c.1 - a.1) * (d.2 - a.2) - (c.2 - a.2) * (d.1 - a.1))
          = (c.1 - a.1) * ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) -
            (d.1 - a.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
        _ = (c.1 - a.1) * 0 - (d.1 - a.1) * 0 := by rw [h2, h1, sub_self, sub_self]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hx)
  · have hx0 : b.1 = a.1 := sub_eq_zero.mp (not_ne_iff.mp hx)
    have hy : b.2 - a.2 ≠ 0 := by
      intro hy0; apply hab; exact Prod.ext hx0.symm (sub_eq_zero.mp hy0).symm
    have hc1 : c.1 - a.1 = 0 := by
      have : -(b.2 - a.2) * (c.1 - a.1) = 0 := by rw [hx0] at h1; linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hy)
    have hd1 : d.1 - a.1 = 0 := by
      have : -(b.2 - a.2) * (d.1 - a.1) = 0 := by rw [hx0] at h2; linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hy)
    rw [hc1, hd1]; ring

lemma primVec_collinear_rInfVec_eq {n : ℕ} {a b c : Fin n × Fin n}
    (hab : b ≠ a) (hac : c ≠ a)
    (hCol : Collinear (Process.toZ a) (Process.toZ b) (Process.toZ c)) :
    rInfVec (primVec ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))) =
      rInfVec (primVec ((c.1 : ℤ) - (a.1 : ℤ), (c.2 : ℤ) - (a.2 : ℤ))) := by
  set vb : ℤ × ℤ := ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))
  set vc : ℤ × ℤ := ((c.1 : ℤ) - (a.1 : ℤ), (c.2 : ℤ) - (a.2 : ℤ))
  have hvb : vb ≠ (0, 0) := fun h => hab (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; dsimp [vb] at this; omega))
    (Fin.ext (by have := congrArg Prod.snd h; dsimp [vb] at this; omega)))
  have hvc : vc ≠ (0, 0) := fun h => hac (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; dsimp [vc] at this; omega))
    (Fin.ext (by have := congrArg Prod.snd h; dsimp [vc] at this; omega)))
  set eb := primVec vb
  set ec := primVec vc
  have hPb : IsPrimitiveVec eb := isPrimitiveVec_primVec hvb
  have hPc : IsPrimitiveVec ec := isPrimitiveVec_primVec hvc
  have hgb : 0 < gcdVec vb := gcdVec_pos_of_ne_zero hvb
  have hgc : 0 < gcdVec vc := gcdVec_pos_of_ne_zero hvc
  have hmb := mul_primVec_eq vb
  have hmc := mul_primVec_eq vc
  have hDet0 : eb.1 * ec.2 = eb.2 * ec.1 := by
    unfold Collinear Process.toZ at hCol
    have hb1 : vb.1 = (gcdVec vb : ℤ) * eb.1 := (congrArg Prod.fst hmb).symm
    have hb2 : vb.2 = (gcdVec vb : ℤ) * eb.2 := (congrArg Prod.snd hmb).symm
    have hc1 : vc.1 = (gcdVec vc : ℤ) * ec.1 := (congrArg Prod.fst hmc).symm
    have hc2 : vc.2 = (gcdVec vc : ℤ) * ec.2 := (congrArg Prod.snd hmc).symm
    have hMul : ((gcdVec vb : ℤ) * (gcdVec vc : ℤ)) * (eb.1 * ec.2 - eb.2 * ec.1) = 0 := by
      have : vb.1 * vc.2 - vb.2 * vc.1 = 0 := sub_eq_zero.mpr hCol
      rw [hb1, hb2, hc1, hc2] at this; linarith
    have hNe : (gcdVec vb : ℤ) * (gcdVec vc : ℤ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hgb.ne') (by exact_mod_cast hgc.ne')
    linarith [(mul_eq_zero.mp hMul).resolve_left hNe]
  have hNatEq : eb.1.natAbs * ec.2.natAbs = eb.2.natAbs * ec.1.natAbs := by
    have := congrArg Int.natAbs hDet0; simpa [Int.natAbs_mul] using this
  have hCopB : Nat.Coprime eb.1.natAbs eb.2.natAbs := hPb
  have hCopC : Nat.Coprime ec.1.natAbs ec.2.natAbs := hPc
  have h1 : eb.1.natAbs = ec.1.natAbs := Nat.dvd_antisymm
    (hCopB.dvd_of_dvd_mul_left ⟨ec.2.natAbs, hNatEq.symm⟩)
    (hCopC.dvd_of_dvd_mul_left ⟨eb.2.natAbs, by rw [mul_comm ec.2.natAbs, hNatEq, mul_comm]⟩)
  have h2 : eb.2.natAbs = ec.2.natAbs := Nat.dvd_antisymm
    (hCopB.symm.dvd_of_dvd_mul_left ⟨ec.1.natAbs, hNatEq⟩)
    (hCopC.symm.dvd_of_dvd_mul_left ⟨eb.1.natAbs, by rw [mul_comm ec.1.natAbs, ← hNatEq, mul_comm]⟩)
  unfold rInfVec; rw [h1, h2]

/-- Two distinct lattice lines intersect in at most `1` grid point! -/
lemma card_primLine_inter_ne_le_one {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n × Fin n}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hDist : ¬ Collinear (Process.toZ u₁) (Process.toZ v₁) (Process.toZ u₂) ∨
             ¬ Collinear (Process.toZ u₁) (Process.toZ v₁) (Process.toZ v₂)) :
    (primLinePts u₁ v₁ ∩ primLinePts u₂ v₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  have hx1 : Collinear (Process.toZ u₁) (Process.toZ v₁) (Process.toZ x) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  have hx2 : Collinear (Process.toZ u₂) (Process.toZ v₂) (Process.toZ x) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hy1 : Collinear (Process.toZ u₁) (Process.toZ v₁) (Process.toZ y) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
  have hy2 : Collinear (Process.toZ u₂) (Process.toZ v₂) (Process.toZ y) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  have hxyZ : Process.toZ x ≠ Process.toZ y := fun h => hxy (toZ_injective h)
  have h1Z : Process.toZ u₁ ≠ Process.toZ v₁ := fun h => h1 (toZ_injective h)
  have h2Z : Process.toZ u₂ ≠ Process.toZ v₂ := fun h => h2 (toZ_injective h)
  have hColOn : ∀ z : ℤ × ℤ, Collinear (Process.toZ u₂) (Process.toZ v₂) z →
      Collinear (Process.toZ u₁) (Process.toZ v₁) z := fun z hz => by
    -- `x, y, z` are all on line `(u₂, v₂)` and `x ≠ y`, so `Collinear x y z`, while `x, y` are on `(u₁, v₁)`!
    have hX1 : Collinear (Process.toZ x) (Process.toZ y) (Process.toZ u₁) :=
      (collinear_symm_123 (collinear_trans_of_ne h1Z hx1 hy1)).2.2.2.1
    have hV1 : Collinear (Process.toZ x) (Process.toZ y) (Process.toZ v₁) :=
      (collinear_symm_123 (collinear_trans_of_ne h1Z.symm (collinear_symm_123 hx1).1 (collinear_symm_123 hy1).1)).2.2.2.1
    have hXZ : Collinear (Process.toZ u₂) (Process.toZ x) (Process.toZ y) := collinear_trans_of_ne h2Z hx2 hy2
    have hXYZ : Collinear (Process.toZ x) (Process.toZ y) z := by
      by_cases hxu : Process.toZ x = Process.toZ u₂
      · rw [hxu]
        exact collinear_trans_of_ne h2Z hy2 hz
      · have hCol2 : Collinear (Process.toZ x) (Process.toZ u₂) z :=
          (collinear_symm_123 (collinear_trans_of_ne h2Z hx2 hz)).1
        have hCol3 : Collinear (Process.toZ x) (Process.toZ u₂) (Process.toZ y) :=
          (collinear_symm_123 hXZ).1
        exact collinear_trans_of_ne hxu hCol3 hCol2
    -- Now `u₁, v₁, z` all lie on the line through `x ≠ y`!
    have hU1Z : Collinear (Process.toZ x) (Process.toZ u₁) z := collinear_trans_of_ne hxyZ hX1 hXYZ
    have hU1V1 : Collinear (Process.toZ x) (Process.toZ u₁) (Process.toZ v₁) := collinear_trans_of_ne hxyZ hX1 hV1
    by_cases hxu1 : Process.toZ x = Process.toZ u₁
    · rw [← hxu1]
      -- `x = u₁`, so `x, y, v₁` and `x, y, z` collinear with `x ≠ y`!
      exact collinear_trans_of_ne hxyZ hV1 hXYZ
    · exact collinear_trans_of_ne (Ne.symm hxu1) (collinear_symm_123 hU1V1).1 (collinear_symm_123 hU1Z).1
  rcases hDist with hNu | hNv
  · exact hNu (hColOn (Process.toZ u₂) (by unfold Collinear; ring))
  · exact hNv (hColOn (Process.toZ v₂) (by unfold Collinear; ring))

/-- Concrete cone-pair count bound on `primLinePts p₁ p₂` directly from `concrete_cone_weightSum_le`! -/
lemma card_cone_pairs_le {n RB2 : ℕ} (hn : 1 ≤ n) (hRB2 : 1 ≤ RB2)
    {a p₁ p₂ : Fin n × Fin n} (hp : p₁ ≠ p₂)
    (hNotCol : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a)) :
    let e := primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))
    let S_cone := (primLinePts p₁ p₂).filter fun w₀ =>
      RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ)))
    (∑ w₀ ∈ S_cone, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) ≤
      3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) *
        (1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
  intro e S_cone
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hDiffNe : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply hp
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hPrim : IsPrimitiveVec e := isPrimitiveVec_primVec hDiffNe
  have hgPos : 0 < gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) :=
    gcdVec_pos_of_ne_zero hDiffNe
  have hMulE := mul_primVec_eq ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))
  have hP₀ : det2 ((a.1 : ℤ) - (p₁.1 : ℤ), (a.2 : ℤ) - (p₁.2 : ℤ)) e ≠ 0 := by
    intro h0; apply hNotCol; unfold Collinear Process.toZ
    set g : ℤ := (gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) : ℤ)
    have h1 : (p₂.1 : ℤ) - (p₁.1 : ℤ) = g * e.1 := (congrArg Prod.fst hMulE).symm
    have h2 : (p₂.2 : ℤ) - (p₁.2 : ℤ) = g * e.2 := (congrArg Prod.snd hMulE).symm
    unfold det2 at h0; dsimp only at h0 ⊢
    rw [h1, h2]; nlinarith
  have hSubCone : S_cone ⊆ (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
      det2 e ((z.1 : ℤ) - (p₁.1 : ℤ), (z.2 : ℤ) - (p₁.2 : ℤ)) = 0 ∧
      (RB2 : ℝ) < rPair (Process.toZ a) (Process.toZ z) := by
    intro w₀ hw₀
    rcases Finset.mem_filter.mp hw₀ with ⟨hLine, hGt⟩
    have hCol : Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ w₀) :=
      (Finset.mem_filter.mp hLine).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ?_, ?_⟩
    · unfold Collinear Process.toZ at hCol
      set g : ℤ := (gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) : ℤ)
      have h1 : (p₂.1 : ℤ) - (p₁.1 : ℤ) = g * e.1 := (congrArg Prod.fst hMulE).symm
      have h2 : (p₂.2 : ℤ) - (p₁.2 : ℤ) = g * e.2 := (congrArg Prod.snd hMulE).symm
      dsimp only at hCol; rw [h1, h2] at hCol
      have hFact : g * det2 e ((w₀.1 : ℤ) - (p₁.1 : ℤ), (w₀.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
        unfold det2; dsimp only; linarith
      exact (mul_eq_zero.mp hFact).resolve_left (by dsimp only [g]; exact_mod_cast hgPos.ne')
    · exact lt_of_lt_of_le (by exact_mod_cast hGt) (rInfVec_primVec_le_rPair a w₀)
  have hW := concrete_cone_weightSum_le hn a (Process.toZ p₁) e (R := (RB2 : ℝ)) (C_pl := (n : ℝ))
    hPrim hP₀ hRB2Pos hnPos.le
  have hDetBd : (det2 ((a.1 : ℤ) - (p₁.1 : ℤ), (a.2 : ℤ) - (p₁.2 : ℤ)) e).natAbs ≤ 4 * n ^ 2 := by
    have he1 : e.1.natAbs ≤ n := by
      have h1 : (gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) * e.1.natAbs =
          ((p₂.1 : ℤ) - (p₁.1 : ℤ)).natAbs := by
        have := congrArg (fun x : ℤ => x.natAbs) (congrArg Prod.fst hMulE)
        simpa [Int.natAbs_mul] using this
      have hBound : ((p₂.1 : ℤ) - (p₁.1 : ℤ)).natAbs ≤ n := by omega
      have hLe : e.1.natAbs ≤ gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) * e.1.natAbs :=
        Nat.le_mul_of_pos_left _ hgPos
      omega
    have he2 : e.2.natAbs ≤ n := by
      have h2 : (gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) * e.2.natAbs =
          ((p₂.2 : ℤ) - (p₁.2 : ℤ)).natAbs := by
        have := congrArg (fun x : ℤ => x.natAbs) (congrArg Prod.snd hMulE)
        simpa [Int.natAbs_mul] using this
      have hBound : ((p₂.2 : ℤ) - (p₁.2 : ℤ)).natAbs ≤ n := by omega
      have hLe : e.2.natAbs ≤ gcdVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) * e.2.natAbs :=
        Nat.le_mul_of_pos_left _ hgPos
      omega
    have ha1 : ((a.1 : ℤ) - (p₁.1 : ℤ)).natAbs ≤ n := by omega
    have ha2 : ((a.2 : ℤ) - (p₁.2 : ℤ)).natAbs ≤ n := by omega
    have hAbs : (det2 ((a.1 : ℤ) - (p₁.1 : ℤ), (a.2 : ℤ) - (p₁.2 : ℤ)) e).natAbs ≤
        ((a.1 : ℤ) - (p₁.1 : ℤ)).natAbs * e.2.natAbs + ((a.2 : ℤ) - (p₁.2 : ℤ)).natAbs * e.1.natAbs := by
      unfold det2; exact le_trans (Int.natAbs_sub_le _ _) (by rw [Int.natAbs_mul, Int.natAbs_mul])
    have hm1 := Nat.mul_le_mul ha1 he2; have hm2 := Nat.mul_le_mul ha2 he1
    nlinarith
  have hTau : ((det2 ((a.1 : ℤ) - (p₁.1 : ℤ), (a.2 : ℤ) - (p₁.2 : ℤ)) e).natAbs.divisors.card : ℝ) ≤
      (tauMax (4 * n ^ 2) : ℝ) := by
    exact_mod_cast divisors_card_le_tauMax (Int.natAbs_pos.mpr hP₀) hDetBd
  have hSq2 : 2 * Real.sqrt 2 ≤ 3 := by
    have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hTermEq : ∀ w₀ : Fin n × Fin n,
      (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ) =
      ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p ≠ a ∧ Collinear (Process.toZ a) (Process.toZ w₀) (Process.toZ p)),
        (n : ℝ) / (n : ℝ) := fun w₀ => by
    rw [div_self hnPos.ne', Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext w₁; simp only [primLinePts, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hSumLe :
      (∑ w₀ ∈ S_cone, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) ≤
      2 * Real.sqrt 2 * (n : ℝ) *
        ((det2 ((a.1 : ℤ) - (p₁.1 : ℤ), (a.2 : ℤ) - (p₁.2 : ℤ)) e).natAbs.divisors.card : ℝ) *
        (1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
    simp_rw [hTermEq]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubCone
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => div_nonneg hnPos.le hnPos.le)) hW
  have hBracketNN : 0 ≤ 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have : 0 ≤ rEuclid e := Real.sqrt_nonneg _
    positivity
  calc _ ≤ 2 * Real.sqrt 2 * (n : ℝ) *
          ((det2 ((a.1 : ℤ) - (p₁.1 : ℤ), (a.2 : ℤ) - (p₁.2 : ℤ)) e).natAbs.divisors.card : ℝ) *
          (1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := hSumLe
    _ ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) *
          (1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
        apply mul_le_mul_of_nonneg_right _ hBracketNN
        exact mul_le_mul (mul_le_mul_of_nonneg_right hSq2 hnPos.le) hTau (Nat.cast_nonneg _) (by positivity)

/-- Concrete 4-cycle triple count bound directly from `concrete_fourCycle_weightSum_le` (`C_pl = n`). -/
lemma card_fourCycle_triples_le {n : ℕ} (hn8 : 8 ≤ n) (a b : Fin n × Fin n) :
    let W_off : Finset (Fin n × Fin n) := Finset.univ.filter fun w => ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ w)
    (∑ w ∈ W_off,
      (((primLinePts a w).filter fun p => p ≠ a).card : ℝ) *
      (((primLinePts b w).filter fun p => p ≠ b).card : ℝ)) ≤
      16000 * ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by
  intro W_off
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let K : ℕ := Nat.clog 2 (2 * n)
  have hK : 2 * n ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) (2 * n)
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hKLe : (K : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hKPos : 1 ≤ K := by
      have : 0 < K := Nat.clog_pos (by decide : 1 < 2) (by omega)
      omega
    have hLt : (2 : ℝ) ^ (K - 1) < (2 * n : ℕ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * n)
    have hLogLt := Real.log_lt_log (by positivity) hLt
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hnPos.ne'] at hLogLt
    have hL2Lo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hL2Hi : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hCast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hKPos, Nat.cast_one]
    rw [hCast] at hLogLt
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKPos
    nlinarith only [hLogLt, hL2Lo, hL2Hi, hK1, hLogGe2]
  have h4c := concrete_fourCycle_weightSum_le hn1 hK a b (C_pl := (n : ℝ)) hnPos.le
  have hLHS :
      (∑ w ∈ W_off,
        (((primLinePts a w).filter fun p => p ≠ a).card : ℝ) *
        (((primLinePts b w).filter fun p => p ≠ b).card : ℝ)) =
      ∑ w ∈ W_off,
        ∑ _p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ a ∧ Collinear (Process.toZ a) (Process.toZ w) (Process.toZ p)),
        ∑ _p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ b ∧ Collinear (Process.toZ b) (Process.toZ w) (Process.toZ p)),
          ((n : ℝ) / (n : ℝ)) * ((n : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp_rw [div_self hnPos.ne', mul_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1 <;> (congr 2; ext p; simp only [primLinePts, Finset.mem_filter, Finset.mem_univ, true_and, and_comm])
  rw [hLHS]
  have hKSq : (K : ℝ) ^ 2 ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
    have := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) K]) hKLe; linarith
  calc _ ≤ 1000 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := h4c
    _ ≤ 1000 * (n : ℝ) ^ 2 * (16 * (Real.log (n : ℝ)) ^ 2) * (tauMax (4 * n ^ 2) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hKSq (by positivity)
    _ = 16000 * ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by ring

/-! ### 2. Unpinned Simple-Path Bridge Family & Exact Segment-Induction Bound -/

/-- Extended vertex evaluation of a `(2 * ℓ - 1)`-vertex bridge map `f` between fixed `x₀` and `x_ℓ`. -/
def bridgeExt {n ℓ : ℕ} (x₀ x_ℓ : Fin n × Fin n)
    (f : Fin (2 * ℓ - 1) → Fin n × Fin n) (i : Fin (2 * ℓ + 1)) : Fin n × Fin n :=
  if h0 : i.1 = 0 then x₀
  else if hL : i.1 = 2 * ℓ then x_ℓ
  else f ⟨i.1 - 1, by have := i.2; omega⟩

/-- Placement mask `Fin (2 * ℓ - 1) → Bool` induced by `midPlaced : Fin ℓ → Bool`
    (internal junctions `1, 3, ..., 2*ℓ - 3` are ALWAYS open `false`; middles `0, 2, ..., 2*ℓ - 2` follow `midPlaced`). -/
def bridgeIsPl {ℓ : ℕ} (midPlaced : Fin ℓ → Bool) (i : Fin (2 * ℓ - 1)) : Bool :=
  if h : i.1 % 2 = 0 then midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ else false

/-- Deterministic `ℓ`-triple unpinned Band-3 simple-path bridge family between fixed `x₀` and `x_ℓ`! -/
noncomputable def bridgeFamily {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 ℓ : ℕ)
    (x₀ x_ℓ : Fin n × Fin n) (cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell R0) :
    Finset (Fin (2 * ℓ - 1) → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    (∀ i : Fin (2 * ℓ - 1), f i ≠ x₀ ∧ f i ≠ x_ℓ ∧ f i ∈ paperRefinedCellPts hn R0 M_dir (cellOf i)) ∧
    (∀ j : Fin ℓ,
      Collinear (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j.1, by omega⟩))
        (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j.1 + 1, by omega⟩))
        (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j.1 + 2, by omega⟩)) ∧
      RB2 < rInfVec (primVec (
        ((bridgeExt x₀ x_ℓ f ⟨2 * j.1 + 2, by omega⟩).1 : ℤ) -
          ((bridgeExt x₀ x_ℓ f ⟨2 * j.1, by omega⟩).1 : ℤ),
        ((bridgeExt x₀ x_ℓ f ⟨2 * j.1 + 2, by omega⟩).2 : ℤ) -
          ((bridgeExt x₀ x_ℓ f ⟨2 * j.1, by omega⟩).2 : ℤ)))) ∧
    (∀ j₁ j₂ : Fin ℓ, j₁ ≠ j₂ →
      ¬ Collinear (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j₁.1, by omega⟩))
          (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j₁.1 + 2, by omega⟩))
          (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j₂.1, by omega⟩)) ∨
      ¬ Collinear (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j₁.1, by omega⟩))
          (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j₁.1 + 2, by omega⟩))
          (Process.toZ (bridgeExt x₀ x_ℓ f ⟨2 * j₂.1 + 2, by omega⟩)))

/-- Pure geometric segment family of length `r ≥ 1` between `a ≠ b` (no cell restriction, used for
    clean strong induction on `r` with arbitrary pinned middle subset `P_pin ⊆ Fin r`). -/
noncomputable def geoSegFamily {n : ℕ} (RB2 r : ℕ) (a b : Fin n × Fin n) :
    Finset (Fin (2 * r - 1) → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    (∀ i : Fin (2 * r - 1), f i ≠ a ∧ f i ≠ b) ∧
    (∀ j : Fin r,
      Collinear (Process.toZ (bridgeExt a b f ⟨2 * j.1, by omega⟩))
        (Process.toZ (bridgeExt a b f ⟨2 * j.1 + 1, by omega⟩))
        (Process.toZ (bridgeExt a b f ⟨2 * j.1 + 2, by omega⟩)) ∧
      RB2 < rInfVec (primVec (
        ((bridgeExt a b f ⟨2 * j.1 + 2, by omega⟩).1 : ℤ) -
          ((bridgeExt a b f ⟨2 * j.1, by omega⟩).1 : ℤ),
        ((bridgeExt a b f ⟨2 * j.1 + 2, by omega⟩).2 : ℤ) -
          ((bridgeExt a b f ⟨2 * j.1, by omega⟩).2 : ℤ)))) ∧
    (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      ¬ Collinear (Process.toZ (bridgeExt a b f ⟨2 * j₁.1, by omega⟩))
          (Process.toZ (bridgeExt a b f ⟨2 * j₁.1 + 2, by omega⟩))
          (Process.toZ (bridgeExt a b f ⟨2 * j₂.1, by omega⟩)) ∨
      ¬ Collinear (Process.toZ (bridgeExt a b f ⟨2 * j₁.1, by omega⟩))
          (Process.toZ (bridgeExt a b f ⟨2 * j₁.1 + 2, by omega⟩))
          (Process.toZ (bridgeExt a b f ⟨2 * j₂.1 + 2, by omega⟩)))

/-- **JUNCTION-UNPINNED SEGMENT INDUCTION (`card_geoSeg_pin_le`)**:
    For EVERY `n ≥ 8`, `1 ≤ RB2`, `r ≥ 1`, distinct `a ≠ b`, pinned middle subset `P_pin ⊆ Fin r`,
    and middle pinning `ψ_mid : Fin r → Fin n × Fin n`, the geometric count of length-`r` segments
    `f ∈ geoSegFamily RB2 r a b` agreeing with `ψ_mid` on `P_pin` satisfies:
    - `r = 1`: `≤ (if 0 ∈ P_pin then 1 else 3 * n)` (`≤ 3 * n * n^{-|P_pin|}`)!
    - `r ≥ 2`: `≤ 16000 * 24^(r - 2) * tauMax (4 * n²) * (ln n)^r * n^{2 * r - 2 - |P_pin|}`! -/
theorem card_geoSeg_pin_le {n RB2 : ℕ} (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) :
    ∀ r : ℕ, 1 ≤ r →
      ∀ (a b : Fin n × Fin n), a ≠ b →
        ∀ (P_pin : Finset (Fin r)) (ψ_mid : Fin r → Fin n × Fin n),
          let F := (geoSegFamily RB2 r a b).filter fun f =>
            ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j
          if r = 1 then
            (F.card : ℝ) ≤ 3 * ((n : ℝ) ^ (1 - P_pin.card))
          else
            (F.card : ℝ) ≤ 16000 * (24 : ℝ) ^ (r - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r * ((n : ℝ) ^ (2 * r - 2 - P_pin.card)) := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
    exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r' ih =>
    intro _ a b hab P_pin ψ_mid F
    cases r' with
    | zero =>
      -- Base case `r = 1`: single middle vertex `f 0 ∈ primLinePts a b` with `RB2 < r_∞(a, b)`!
      rw [if_pos rfl]
      by_cases h0 : (⟨0, by omega⟩ : Fin 1) ∈ P_pin
      · have hCard1 : P_pin.card = 1 := le_antisymm
          (le_trans (Finset.card_le_univ P_pin) (by simp)) (Finset.card_pos.mpr ⟨_, h0⟩)
        rw [hCard1, Nat.sub_self, pow_zero, mul_one]
        have hFLe1 : F.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro f₁ hf₁ f₂ hf₂; funext i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi]
          exact ((Finset.mem_filter.mp hf₁).2 ⟨0, by omega⟩ h0).trans
            ((Finset.mem_filter.mp hf₂).2 ⟨0, by omega⟩ h0).symm
        exact le_trans (show (F.card : ℝ) ≤ 1 by exact_mod_cast hFLe1) (by norm_num)
      · have hCard0 : P_pin.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
          have hje : j = ⟨0, by omega⟩ := Fin.ext (by omega)
          exact h0 (hje ▸ hj))
        rw [hCard0, Nat.sub_zero, pow_one]
        by_cases hEmp : F = ∅
        · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
        · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          have hSpec0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
          have hHS : RB2 < rInfVec (primVec ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))) := by
            have := (hSpec0.2.2.1 ⟨0, by omega⟩).2
            simpa [bridgeExt] using this
          have hSub : F.image (fun f => f ⟨0, by omega⟩) ⊆ primLinePts a b := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
            have hCol := ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.1 ⟨0, by omega⟩).1
            simp only [bridgeExt, ↓reduceDIte, show (0 : ℕ) ≠ 2 * 1 by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * 1 by omega,
              show (2 : ℕ) ≠ 0 by omega] at hCol
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.1⟩
          have hInj : Set.InjOn (fun f : Fin (2 * (0 + 1) - 1) → Fin n × Fin n => f ⟨0, by omega⟩) (F : Set _) := by
            intro f₁ _ f₂ _ hEq; funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi]; exact hEq
          have hCardF : (F.card : ℝ) ≤ ((primLinePts a b).card : ℝ) := by
            rw [← Finset.card_image_of_injOn hInj]; exact_mod_cast Finset.card_le_card hSub
          have hLine := card_primLinePts_le_of_rInf_gt hRB2 hab hHS
          have h2n : 2 * (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) := by
            rw [div_le_iff₀ hRB2Pos]; have : (1 : ℝ) ≤ (RB2 : ℝ) := (by exact_mod_cast hRB2); nlinarith
          have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
    | succ r'' =>
      rw [if_neg (by omega)]
      cases r'' with
      | zero =>
        -- Base case `r = 2` (4-cycle `(a, u₀, z₁, u₁, b)` with `u₀ = f 0`, `z₁ = f 1`, `u₁ = f 2`)!
        simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
        let j0 : Fin 2 := 0
        let j1 : Fin 2 := 1
        have hCardP : P_pin.card ≤ 2 := le_trans (Finset.card_le_univ P_pin) (by simp)
        -- Helper: for any `f ∈ F`, `¬ Collinear a b (f 1)` and `Collinear a (f 1) (f 0)` and `Collinear b (f 1) (f 2)`!
        have hFProps : ∀ f ∈ F,
            ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ (f ⟨1, by omega⟩)) ∧
            f ⟨0, by omega⟩ ≠ a ∧ Collinear (Process.toZ a) (Process.toZ (f ⟨1, by omega⟩)) (Process.toZ (f ⟨0, by omega⟩)) ∧
            f ⟨2, by omega⟩ ≠ b ∧ Collinear (Process.toZ b) (Process.toZ (f ⟨1, by omega⟩)) (Process.toZ (f ⟨2, by omega⟩)) ∧
            RB2 < rInfVec (primVec (((f ⟨1, by omega⟩).1 : ℤ) - (a.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (a.2 : ℤ))) ∧
            RB2 < rInfVec (primVec (((f ⟨1, by omega⟩).1 : ℤ) - (b.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (b.2 : ℤ))) := by
          intro f hf
          have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hC0 := (hG.2.2.1 j0).1
          have hC1 := (hG.2.2.1 j1).1
          have hR0 := (hG.2.2.1 j0).2
          have hR1 := (hG.2.2.1 j1).2
          have hNC := hG.2.2.2 j0 j1 (by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
          simp only [bridgeExt, j0, j1] at hC0 hC1 hR0 hR1 hNC
          norm_num at hC0 hC1 hR0 hR1 hNC
          have h0Eq : (0 : Fin (2 * (0 + 1 + 1) - 1)) = ⟨0, by omega⟩ := rfl
          have h1Eq : (1 : Fin (2 * (0 + 1 + 1) - 1)) = ⟨1, by omega⟩ := rfl
          have h2Eq : (2 : Fin (2 * (0 + 1 + 1) - 1)) = ⟨2, by omega⟩ := rfl
          simp only [h0Eq, h1Eq, h2Eq] at hC0 hC1 hR0 hR1 hNC
          have hNotCol : ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ (f ⟨1, by omega⟩)) := by
            rcases hNC with hA | hB
            · exact absurd (by unfold Collinear; ring) hA
            · exact fun h => hB (collinear_symm_123 h).2.1
          have hR1Sym : RB2 < rInfVec (primVec (((f ⟨1, by omega⟩).1 : ℤ) - (b.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (b.2 : ℤ))) := by
            have hNeg : rInfVec (primVec (((f ⟨1, by omega⟩).1 : ℤ) - (b.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (b.2 : ℤ))) =
                rInfVec (primVec ((b.1 : ℤ) - ((f ⟨1, by omega⟩).1 : ℤ), (b.2 : ℤ) - ((f ⟨1, by omega⟩).2 : ℤ))) := by
              have hEq : (((f ⟨1, by omega⟩).1 : ℤ) - (b.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (b.2 : ℤ)) =
                  (-((b.1 : ℤ) - ((f ⟨1, by omega⟩).1 : ℤ)), -((b.2 : ℤ) - ((f ⟨1, by omega⟩).2 : ℤ))) := by ext <;> ring
              rw [hEq]
              let v : ℤ × ℤ := ((b.1 : ℤ) - ((f ⟨1, by omega⟩).1 : ℤ), (b.2 : ℤ) - ((f ⟨1, by omega⟩).2 : ℤ))
              change rInfVec (primVec (-v.1, -v.2)) = rInfVec (primVec v)
              have hgEq : gcdVec (-v.1, -v.2) = gcdVec v := by unfold gcdVec; simp only [Int.natAbs_neg]
              unfold rInfVec primVec; dsimp only
              rw [hgEq, Int.neg_ediv_of_dvd (gcdVec_dvd_fst v), Int.neg_ediv_of_dvd (gcdVec_dvd_snd v)]
              simp only [Int.natAbs_neg]
            rw [hNeg]; exact hR1
          exact ⟨hNotCol, (hG.2.1 ⟨0, by omega⟩).1, (collinear_symm_123 hC0).2.1,
            (hG.2.1 ⟨2, by omega⟩).2, (collinear_symm_123 hC1).2.2.2.2, hR0, hR1Sym⟩
        by_cases hj0 : j0 ∈ P_pin <;> by_cases hj1 : j1 ∈ P_pin
        · -- `P_pin = {0, 1}` (`|P_pin| = 2`): `f 1 ∈ primLinePts a (ψ 0) ∩ primLinePts b (ψ 1)` (`≤ 1` choice!)
          have hC2 : P_pin.card = 2 := le_antisymm hCardP (by
            have hSub : ({j0, j1} : Finset (Fin 2)) ⊆ P_pin := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> assumption
            exact le_trans (by simp [j0, j1]) (Finset.card_le_card hSub))
          rw [hC2]; norm_num
          by_cases hEmp : F = ∅
          · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
          · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
            have hP0 := hFProps f₀ hf₀
            have hf00 : f₀ ⟨0, by omega⟩ = ψ_mid j0 := (Finset.mem_filter.mp hf₀).2 j0 hj0
            have hf02 : f₀ ⟨2, by omega⟩ = ψ_mid j1 := (Finset.mem_filter.mp hf₀).2 j1 hj1
            have hNe0 : a ≠ ψ_mid j0 := (hf00 ▸ hP0.2.1).symm
            have hNe1 : b ≠ ψ_mid j1 := (hf02 ▸ hP0.2.2.2.1).symm
            have hDist : ¬ Collinear (Process.toZ a) (Process.toZ (ψ_mid j0)) (Process.toZ b) ∨
                ¬ Collinear (Process.toZ a) (Process.toZ (ψ_mid j0)) (Process.toZ (ψ_mid j1)) := by
              left; intro hColB; apply hP0.1
              have hC0' : Collinear (Process.toZ a) (Process.toZ (ψ_mid j0)) (Process.toZ (f₀ ⟨1, by omega⟩)) :=
                hf00 ▸ (collinear_symm_123 hP0.2.2.1).2.1
              exact collinear_trans_of_ne (fun h => hNe0 (toZ_injective h)) hColB hC0'
            have hSub1 : F.image (fun f => f ⟨1, by omega⟩) ⊆ primLinePts a (ψ_mid j0) ∩ primLinePts b (ψ_mid j1) := by
              intro z hz
              rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
              have hPf := hFProps f hf
              have hf0 : f ⟨0, by omega⟩ = ψ_mid j0 := (Finset.mem_filter.mp hf).2 j0 hj0
              have hf2 : f ⟨2, by omega⟩ = ψ_mid j1 := (Finset.mem_filter.mp hf).2 j1 hj1
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ (collinear_symm_123 hPf.2.2.1).2.1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2 ▸ (collinear_symm_123 hPf.2.2.2.2.1).2.1⟩⟩
            have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f ⟨1, by omega⟩) (F : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
              · exact ((Finset.mem_filter.mp hf₁).2 j0 hj0).trans ((Finset.mem_filter.mp hf₂).2 j0 hj0).symm
              · exact hEq
              · exact ((Finset.mem_filter.mp hf₁).2 j1 hj1).trans ((Finset.mem_filter.mp hf₂).2 j1 hj1).symm
            have hF1 : F.card ≤ 1 := by
              rw [← Finset.card_image_of_injOn hInj]
              exact le_trans (Finset.card_le_card hSub1) (card_primLine_inter_ne_le_one hNe0 hNe1 hDist)
            have hF1R : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF1
            have hLogSq : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
            nlinarith
        · -- `P_pin = {0}` (`|P_pin| = 1`): `f 1 ∈ primLinePts a (ψ 0)` (`b ∉ L`), `f 2 ∈ primLinePts b (f 1)` → `card_cone_pairs_le`!
          have hC1 : P_pin.card = 1 := by
            have hEq : P_pin = {j0} := by
              ext j; fin_cases j <;> simp [j0, j1, hj0, hj1]
            rw [hEq, Finset.card_singleton]
          rw [hC1]; norm_num
          by_cases hEmp : F = ∅
          · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
          · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
            have hP0 := hFProps f₀ hf₀
            have hf00 : f₀ ⟨0, by omega⟩ = ψ_mid j0 := (Finset.mem_filter.mp hf₀).2 j0 hj0
            have hNe0 : a ≠ ψ_mid j0 := (hf00 ▸ hP0.2.1).symm
            have hNotColB : ¬ Collinear (Process.toZ a) (Process.toZ (ψ_mid j0)) (Process.toZ b) := fun hColB => by
              apply hP0.1
              have hC0' : Collinear (Process.toZ a) (Process.toZ (ψ_mid j0)) (Process.toZ (f₀ ⟨1, by omega⟩)) :=
                hf00 ▸ (collinear_symm_123 hP0.2.2.1).2.1
              exact collinear_trans_of_ne (fun h => hNe0 (toZ_injective h)) hColB hC0'
            let S_cone := (primLinePts a (ψ_mid j0)).filter fun w₀ =>
              RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (b.1 : ℤ), (w₀.2 : ℤ) - (b.2 : ℤ)))
            have hCardLe : (F.card : ℝ) ≤ ∑ w₀ ∈ S_cone, (((primLinePts b w₀).filter fun w₁ => w₁ ≠ b).card : ℝ) := by
              have hPart : F.card ≤ ∑ w₀ ∈ S_cone, (F.filter fun f => f ⟨1, by omega⟩ = w₀).card := by
                have hSub : F ⊆ S_cone.biUnion (fun w₀ => F.filter fun f => f ⟨1, by omega⟩ = w₀) := by
                  intro f hf
                  have hPf := hFProps f hf
                  have hf0 : f ⟨0, by omega⟩ = ψ_mid j0 := (Finset.mem_filter.mp hf).2 j0 hj0
                  refine Finset.mem_biUnion.mpr ⟨f ⟨1, by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ (collinear_symm_123 hPf.2.2.1).2.1⟩,
                     hPf.2.2.2.2.2.2⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
                exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
              have hFib : ∀ w₀ ∈ S_cone, (F.filter fun f => f ⟨1, by omega⟩ = w₀).card ≤
                  ((primLinePts b w₀).filter fun w₁ => w₁ ≠ b).card := fun w₀ _ => by
                have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f ⟨2, by omega⟩)
                    ((F.filter fun f => f ⟨1, by omega⟩ = w₀) : Set _) := by
                  intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
                  · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2 j0 hj0).trans
                      ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2 j0 hj0).symm
                  · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
                  · exact hEq
                have hImg : (F.filter fun f => f ⟨1, by omega⟩ = w₀).image (fun f => f ⟨2, by omega⟩) ⊆
                    (primLinePts b w₀).filter fun w₁ => w₁ ≠ b := by
                  intro w₁ hw₁
                  rcases Finset.mem_image.mp hw₁ with ⟨f, hf, rfl⟩
                  have hPf := hFProps f (Finset.mem_filter.mp hf).1
                  have hf1 := (Finset.mem_filter.mp hf).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1 ▸ hPf.2.2.2.2.1⟩,
                    hPf.2.2.2.1⟩
                rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
              exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
            have hCone := card_cone_pairs_le hn1 hRB2 hNe0 hNotColB
            have hEGe1 : (1 : ℝ) ≤ rEuclid (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))) := by
              have hNeZ : (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := by
                intro h0; apply hNe0
                have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
                exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
              have hPrimE := isPrimitiveVec_primVec hNeZ
              have hRGe1 : 1 ≤ rInfVec (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))) := by
                unfold rInfVec
                by_contra h0; push Not at h0
                have ha : (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))).1.natAbs = 0 := by omega
                have hb : (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))).2.natAbs = 0 := by omega
                unfold IsPrimitiveVec at hPrimE; rw [ha, hb] at hPrimE; simp at hPrimE
              exact le_trans (by exact_mod_cast hRGe1) (rInfVec_le_rEuclid _)
            have hBrLe : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
                  rEuclid (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))) ≤
                10 * (Real.log (n : ℝ)) ^ 2 := by
              have h1 : 1 / (RB2 : ℝ) ≤ 1 := by rw [div_le_one hRB2Pos]; exact_mod_cast hRB2
              have h2 : (4 * Real.log (n : ℝ) + 6) /
                  rEuclid (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))) ≤
                  4 * Real.log (n : ℝ) + 6 := div_le_self (by linarith) hEGe1
              nlinarith
            have hFin := le_trans hCardLe hCone
            have hMul := mul_le_mul_of_nonneg_left hBrLe (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ))
            nlinarith
        · -- `P_pin = {1}` (`|P_pin| = 1`): symmetric `card_cone_pairs_le` on `primLinePts b (ψ 1)`!
          have hC1 : P_pin.card = 1 := by
            have hEq : P_pin = {j1} := by
              ext j; fin_cases j <;> simp [j0, j1, hj0, hj1]
            rw [hEq, Finset.card_singleton]
          rw [hC1]; norm_num
          by_cases hEmp : F = ∅
          · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
          · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
            have hP0 := hFProps f₀ hf₀
            have hf02 : f₀ ⟨2, by omega⟩ = ψ_mid j1 := (Finset.mem_filter.mp hf₀).2 j1 hj1
            have hNe1 : b ≠ ψ_mid j1 := (hf02 ▸ hP0.2.2.2.1).symm
            have hNotColA : ¬ Collinear (Process.toZ b) (Process.toZ (ψ_mid j1)) (Process.toZ a) := fun hColA => by
              apply hP0.1
              have hC1' : Collinear (Process.toZ b) (Process.toZ (ψ_mid j1)) (Process.toZ (f₀ ⟨1, by omega⟩)) :=
                hf02 ▸ (collinear_symm_123 hP0.2.2.2.2.1).2.1
              exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hNe1 (toZ_injective h)) hColA hC1')).1
            let S_cone := (primLinePts b (ψ_mid j1)).filter fun w₀ =>
              RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ)))
            have hCardLe : (F.card : ℝ) ≤ ∑ w₀ ∈ S_cone, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ) := by
              have hPart : F.card ≤ ∑ w₀ ∈ S_cone, (F.filter fun f => f ⟨1, by omega⟩ = w₀).card := by
                have hSub : F ⊆ S_cone.biUnion (fun w₀ => F.filter fun f => f ⟨1, by omega⟩ = w₀) := by
                  intro f hf
                  have hPf := hFProps f hf
                  have hf2 : f ⟨2, by omega⟩ = ψ_mid j1 := (Finset.mem_filter.mp hf).2 j1 hj1
                  refine Finset.mem_biUnion.mpr ⟨f ⟨1, by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2 ▸ (collinear_symm_123 hPf.2.2.2.2.1).2.1⟩,
                     hPf.2.2.2.2.2.1⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
                exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
              have hFib : ∀ w₀ ∈ S_cone, (F.filter fun f => f ⟨1, by omega⟩ = w₀).card ≤
                  ((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card := fun w₀ _ => by
                have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f ⟨0, by omega⟩)
                    ((F.filter fun f => f ⟨1, by omega⟩ = w₀) : Set _) := by
                  intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
                  · exact hEq
                  · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
                  · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2 j1 hj1).trans
                      ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2 j1 hj1).symm
                have hImg : (F.filter fun f => f ⟨1, by omega⟩ = w₀).image (fun f => f ⟨0, by omega⟩) ⊆
                    (primLinePts a w₀).filter fun w₁ => w₁ ≠ a := by
                  intro w₁ hw₁
                  rcases Finset.mem_image.mp hw₁ with ⟨f, hf, rfl⟩
                  have hPf := hFProps f (Finset.mem_filter.mp hf).1
                  have hf1 := (Finset.mem_filter.mp hf).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1 ▸ hPf.2.2.1⟩, hPf.2.1⟩
                rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
              exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
            have hCone := card_cone_pairs_le hn1 hRB2 hNe1 hNotColA
            have hEGe1 : (1 : ℝ) ≤ rEuclid (primVec (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ))) := by
              have hNeZ : (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ)) ≠ (0, 0) := by
                intro h0; apply hNe1
                have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
                exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
              have hPrimE := isPrimitiveVec_primVec hNeZ
              have hRGe1 : 1 ≤ rInfVec (primVec (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ))) := by
                unfold rInfVec
                by_contra h0; push Not at h0
                have ha : (primVec (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ))).1.natAbs = 0 := by omega
                have hb : (primVec (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ))).2.natAbs = 0 := by omega
                unfold IsPrimitiveVec at hPrimE; rw [ha, hb] at hPrimE; simp at hPrimE
              exact le_trans (by exact_mod_cast hRGe1) (rInfVec_le_rEuclid _)
            have hBrLe : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
                  rEuclid (primVec (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ))) ≤
                10 * (Real.log (n : ℝ)) ^ 2 := by
              have h1 : 1 / (RB2 : ℝ) ≤ 1 := by rw [div_le_one hRB2Pos]; exact_mod_cast hRB2
              have h2 : (4 * Real.log (n : ℝ) + 6) /
                  rEuclid (primVec (((ψ_mid j1).1 : ℤ) - (b.1 : ℤ), ((ψ_mid j1).2 : ℤ) - (b.2 : ℤ))) ≤
                  4 * Real.log (n : ℝ) + 6 := div_le_self (by linarith) hEGe1
              nlinarith
            have hFin := le_trans hCardLe hCone
            have hMul := mul_le_mul_of_nonneg_left hBrLe (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ))
            nlinarith
        · -- `P_pin = ∅` (`|P_pin| = 0`): direct `card_fourCycle_triples_le`!
          have hC0 : P_pin.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
            fin_cases j
            · exact hj0 hj
            · exact hj1 hj)
          rw [hC0]; norm_num
          let W_off : Finset (Fin n × Fin n) := Finset.univ.filter fun w => ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ w)
          have hCardLe : (F.card : ℝ) ≤ ∑ w ∈ W_off,
              (((primLinePts a w).filter fun p => p ≠ a).card : ℝ) *
              (((primLinePts b w).filter fun p => p ≠ b).card : ℝ) := by
            have hPart : F.card ≤ ∑ w ∈ W_off, (F.filter fun f => f ⟨1, by omega⟩ = w).card := by
              have hSub : F ⊆ W_off.biUnion (fun w => F.filter fun f => f ⟨1, by omega⟩ = w) := by
                intro f hf
                exact Finset.mem_biUnion.mpr ⟨f ⟨1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFProps f hf).1⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
              exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
            have hFib : ∀ w ∈ W_off, (F.filter fun f => f ⟨1, by omega⟩ = w).card ≤
                ((primLinePts a w).filter fun p => p ≠ a).card * ((primLinePts b w).filter fun p => p ≠ b).card := fun w _ => by
              let proj : (Fin 3 → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
                fun f => (f ⟨0, by omega⟩, f ⟨2, by omega⟩)
              have hInj : Set.InjOn proj ((F.filter fun f => f ⟨1, by omega⟩ = w) : Set _) := by
                intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
                · exact congrArg Prod.fst hEq
                · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
                · exact congrArg Prod.snd hEq
              have hImg : (F.filter fun f => f ⟨1, by omega⟩ = w).image proj ⊆
                  ((primLinePts a w).filter fun p => p ≠ a) ×ˢ ((primLinePts b w).filter fun p => p ≠ b) := by
                intro p hp
                rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
                have hPf := hFProps f (Finset.mem_filter.mp hf).1
                have hf1 := (Finset.mem_filter.mp hf).2
                exact Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1 ▸ hPf.2.2.1⟩, hPf.2.1⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1 ▸ hPf.2.2.2.2.1⟩, hPf.2.2.2.1⟩⟩
              rw [← Finset.card_image_of_injOn hInj, ← Finset.card_product]
              exact Finset.card_le_card hImg
            have hNat := le_trans hPart (Finset.sum_le_sum hFib)
            exact_mod_cast hNat
          have h4c := card_fourCycle_triples_le hn8 a b
          linarith
      | succ k' =>
        -- Inductive step `r = k' + 3 ≥ 3`: peel first triple `(a, f 0, f 1)` and apply IH to `r - 1 = k' + 2 ≥ 2`!
        let r0 := k' + 3
        let r1 := k' + 2
        let tailOf (f : Fin (2 * r0 - 1) → Fin n × Fin n) : Fin (2 * r1 - 1) → Fin n × Fin n :=
          fun i => f ⟨i.1 + 2, by have := i.2; omega⟩
        let P_tail : Finset (Fin r1) := Finset.univ.filter fun j => j.succ ∈ P_pin
        let ψ_tail : Fin r1 → Fin n × Fin n := fun j => ψ_mid j.succ
        -- Fiber bound for ANY fixed `(u₀, z₁)` with `z₁ ≠ b`:
        have hTailFib : ∀ (u₀ z₁ : Fin n × Fin n), z₁ ≠ b →
            ((F.filter fun f => f ⟨0, by omega⟩ = u₀ ∧ f ⟨1, by omega⟩ = z₁).card : ℝ) ≤
              16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card)) := by
          intro u₀ z₁ hz₁b
          have hIH := ih (by omega : 1 ≤ r1) z₁ b hz₁b P_tail ψ_tail
          rw [if_neg (by omega : r1 ≠ 1)] at hIH
          have hInj : Set.InjOn tailOf ((F.filter fun f => f ⟨0, by omega⟩ = u₀ ∧ f ⟨1, by omega⟩ = z₁) : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq; funext i
            by_cases h0 : i.1 = 0
            · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]
              exact (Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm
            · by_cases h1 : i.1 = 1
              · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]
                exact (Finset.mem_filter.mp hf₁).2.2.trans (Finset.mem_filter.mp hf₂).2.2.symm
              · have hEqI := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
                dsimp only [tailOf] at hEqI
                have hIdx : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * r0 - 1)) = i := Fin.ext (by dsimp only; omega)
                rwa [hIdx] at hEqI
          have hSub : (F.filter fun f => f ⟨0, by omega⟩ = u₀ ∧ f ⟨1, by omega⟩ = z₁).image tailOf ⊆
              (geoSegFamily RB2 r1 z₁ b).filter fun g =>
                ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j := by
            intro g hg
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            have hfF := (Finset.mem_filter.mp hf).1
            have hf01 := (Finset.mem_filter.mp hf).2
            have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hPinF := (Finset.mem_filter.mp hfF).2
            have hExtShift : ∀ (mIdx : ℕ) (hm : mIdx < 2 * r1 + 1),
                bridgeExt z₁ b (tailOf f) ⟨mIdx, hm⟩ = bridgeExt a b f ⟨mIdx + 2, by omega⟩ := by
              intro mIdx hm
              unfold bridgeExt tailOf
              by_cases hm0 : mIdx = 0
              · subst hm0
                simp only [↓reduceDIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r0 by omega]
                exact hf01.2.symm
              · by_cases hmL : mIdx = 2 * r1
                · subst hmL
                  simp only [show 2 * r1 ≠ 0 by omega, ↓reduceDIte,
                    show 2 * r1 + 2 = 2 * r0 by omega, show 2 * r0 ≠ 0 by omega]
                · simp only [hm0, hmL, ↓reduceDIte, show mIdx + 2 ≠ 0 by omega,
                    show mIdx + 2 ≠ 2 * r0 by omega]
                  congr 1; exact Fin.ext (by dsimp only; omega)
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
            · intro i₁ i₂ hEq
              have := hG.1 hEq; exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; omega)
            · intro i
              refine ⟨fun hEq => ?_, (hG.2.1 ⟨i.1 + 2, by omega⟩).2⟩
              have hEqF : f ⟨i.1 + 2, by omega⟩ = f ⟨1, by omega⟩ := hEq.trans hf01.2.symm
              have := congrArg Fin.val (hG.1 hEqF); dsimp only at this; omega
            · intro j
              have hS := hG.2.2.1 j.succ
              rw [hExtShift (2 * j.1) (by omega), hExtShift (2 * j.1 + 1) (by omega), hExtShift (2 * j.1 + 2) (by omega)]
              simpa [Fin.val_succ, show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega,
                show 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2 by omega,
                show 2 * (j.1 + 1) + 2 = 2 * j.1 + 2 + 2 by omega] using hS
            · intro j₁ j₂ hne
              have hS := hG.2.2.2 j₁.succ j₂.succ (Fin.succ_injective _ |>.ne hne)
              rw [hExtShift (2 * j₁.1) (by omega), hExtShift (2 * j₁.1 + 2) (by omega),
                  hExtShift (2 * j₂.1) (by omega), hExtShift (2 * j₂.1 + 2) (by omega)]
              simpa [Fin.val_succ, show 2 * (j₁.1 + 1) = 2 * j₁.1 + 2 by omega,
                show 2 * (j₁.1 + 1) + 2 = 2 * j₁.1 + 2 + 2 by omega,
                show 2 * (j₂.1 + 1) = 2 * j₂.1 + 2 by omega,
                show 2 * (j₂.1 + 1) + 2 = 2 * j₂.1 + 2 + 2 by omega] using hS
            · intro j hj
              have hjs : j.succ ∈ P_pin := (Finset.mem_filter.mp hj).2
              dsimp only [tailOf, ψ_tail]
              have hP := hPinF j.succ hjs
              simpa [Fin.val_succ, show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega] using hP
          have hCardLe : (F.filter fun f => f ⟨0, by omega⟩ = u₀ ∧ f ⟨1, by omega⟩ = z₁).card ≤
              ((geoSegFamily RB2 r1 z₁ b).filter fun g =>
                ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j).card := by
            rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
          exact le_trans (by exact_mod_cast hCardLe) hIH
        -- Now split on whether `0 ∈ P_pin`!
        let j0 : Fin r0 := ⟨0, by omega⟩
        by_cases hj0 : j0 ∈ P_pin
        · -- `0 ∈ P_pin`: `P_pin.card = P_tail.card + 1`, and `z₁ ∈ primLinePts a (ψ 0)` (`≤ 3 * n` choices)!
          have hCardP : P_pin.card = P_tail.card + 1 := by
            have hEq : P_pin = insert j0 (P_tail.image Fin.succ) := by
              ext j; simp only [Finset.mem_insert, Finset.mem_image, P_tail, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                revert hj
                refine Fin.cases (fun _ => Or.inl rfl) (fun j' hj' => Or.inr ⟨j', hj', rfl⟩) j
              · rintro (rfl | ⟨j', hj', rfl⟩)
                · exact hj0
                · exact hj'
            rw [hEq, Finset.card_insert_of_notMem (by
              intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq0⟩
              exact Fin.succ_ne_zero j' hEq0), Finset.card_image_of_injective _ (Fin.succ_injective _)]
          have hExpEq : 2 * r0 - 2 - P_pin.card = (2 * r1 - 2 - P_tail.card) + 1 := by
            have : P_tail.card ≤ r1 := le_trans (Finset.card_le_univ _) (by simp)
            omega
          by_cases hEmp : F = ∅
          · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
          · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
            have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
            have hf00 : f₀ ⟨0, by omega⟩ = ψ_mid j0 := (Finset.mem_filter.mp hf₀).2 j0 hj0
            have hNe0 : a ≠ ψ_mid j0 := (hf00 ▸ (hG0.2.1 ⟨0, by omega⟩).1).symm
            have hHS0 : RB2 < rInfVec (primVec (((ψ_mid j0).1 : ℤ) - (a.1 : ℤ), ((ψ_mid j0).2 : ℤ) - (a.2 : ℤ))) := by
              have hR := (hG0.2.2.1 j0).2
              have hC := (hG0.2.2.1 j0).1
              unfold bridgeExt at hR hC; dsimp only [j0] at hR hC
              simp only [Nat.mul_zero, Nat.zero_add, ↓reduceDIte] at hR hC
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at hC
              rw [dif_neg (by omega), dif_neg (by omega)] at hR
              simp only [show (1 : ℕ) - 1 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl] at hR hC
              rw [hf00] at hC
              have hZ1Ne : f₀ ⟨1, by omega⟩ ≠ a := (hG0.2.1 ⟨1, by omega⟩).1
              have hPrimEq := primVec_collinear_rInfVec_eq hNe0.symm hZ1Ne hC
              rw [hPrimEq]; exact hR
            let Z1 := (primLinePts a (ψ_mid j0)).filter fun z₁ => z₁ ≠ b
            have hCardF : (F.card : ℝ) ≤ ∑ z₁ ∈ Z1,
                ((F.filter fun f => f ⟨0, by omega⟩ = ψ_mid j0 ∧ f ⟨1, by omega⟩ = z₁).card : ℝ) := by
              have hSub : F ⊆ Z1.biUnion (fun z₁ => F.filter fun f => f ⟨0, by omega⟩ = ψ_mid j0 ∧ f ⟨1, by omega⟩ = z₁) := by
                intro f hf
                have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                have hf0 : f ⟨0, by omega⟩ = ψ_mid j0 := (Finset.mem_filter.mp hf).2 j0 hj0
                have hC := (hG.2.2.1 j0).1
                unfold bridgeExt at hC; dsimp only [j0] at hC
                simp only [Nat.mul_zero, Nat.zero_add, ↓reduceDIte] at hC
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at hC
                simp only [show (1 : ℕ) - 1 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl] at hC
                rw [hf0] at hC
                refine Finset.mem_biUnion.mpr ⟨f ⟨1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩, (hG.2.1 ⟨1, by omega⟩).2⟩,
                  Finset.mem_filter.mpr ⟨hf, hf0, rfl⟩⟩
              exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
            have hZ1Card : (Z1.card : ℝ) ≤ 3 * (n : ℝ) := by
              have hLine := card_primLinePts_le_of_rInf_gt hRB2 hNe0 hHS0
              have hSubZ : (Z1.card : ℝ) ≤ ((primLinePts a (ψ_mid j0)).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
              have h2n : 2 * (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) := by
                rw [div_le_iff₀ hRB2Pos]; have : (1 : ℝ) ≤ (RB2 : ℝ) := (by exact_mod_cast hRB2); nlinarith
              have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
              linarith
            have hStep : (F.card : ℝ) ≤ (3 * (n : ℝ)) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) := by
              calc (F.card : ℝ)
                  ≤ ∑ _z₁ ∈ Z1, (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                      (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) :=
                    le_trans hCardF (Finset.sum_le_sum fun z₁ hz₁ => hTailFib (ψ_mid j0) z₁ (Finset.mem_filter.mp hz₁).2)
                _ = (Z1.card : ℝ) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                      (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (3 * (n : ℝ)) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                      (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) :=
                    mul_le_mul_of_nonneg_right hZ1Card (by positivity)
            have h3Le : 3 * (n : ℝ) ≤ 24 * Real.log (n : ℝ) * (n : ℝ) := by nlinarith
            have hPow24 : (24 : ℝ) ^ (r0 - 2) = 24 * (24 : ℝ) ^ (r1 - 2) := by
              have : r0 - 2 = (r1 - 2) + 1 := by omega
              rw [this, pow_succ]; ring
            have hPowLog : (Real.log (n : ℝ)) ^ r0 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ r1 := by
              rw [show r0 = r1 + 1 by omega, pow_succ]; ring
            have hPowN : (n : ℝ) ^ (2 * r0 - 2 - P_pin.card) = (n : ℝ) * (n : ℝ) ^ (2 * r1 - 2 - P_tail.card) := by
              rw [hExpEq, pow_succ]; ring
            rw [hPow24, hPowLog, hPowN]
            have hNonneg : 0 ≤ 16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card)) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right h3Le hNonneg]
        · -- `0 ∉ P_pin`: `P_pin.card = P_tail.card`, and `(u₀, z₁)` has `≤ 24 * n² * ln n` choices (`band3CollinearPairs_le_24_sq_log`)!
          have hCardP : P_pin.card = P_tail.card := by
            have hEq : P_pin = P_tail.image Fin.succ := by
              ext j; simp only [Finset.mem_image, P_tail, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                revert hj
                refine Fin.cases (fun h => False.elim (hj0 h)) (fun j' hj' => ⟨j', hj', rfl⟩) j
              · rintro ⟨j', hj', rfl⟩; exact hj'
            rw [hEq, Finset.card_image_of_injective _ (Fin.succ_injective _)]
          have hExpEq : 2 * r0 - 2 - P_pin.card = (2 * r1 - 2 - P_tail.card) + 2 := by
            have : P_tail.card ≤ r1 := le_trans (Finset.card_le_univ _) (by simp)
            omega
          let Pairs : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
            ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun p =>
              p.2 ≠ b ∧ p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2 ∧
              Collinear (Process.toZ a) (Process.toZ p.1) (Process.toZ p.2) ∧
              RB2 < rInfVec (primVec ((p.2.1 : ℤ) - (a.1 : ℤ), (p.2.2 : ℤ) - (a.2 : ℤ)))
          have hPairsCard : (Pairs.card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
            have hSubP : Pairs.card ≤ band3CollinearPairs RB2 a Finset.univ Finset.univ := by
              unfold band3CollinearPairs
              refine Finset.card_le_card fun p hp => ?_
              rcases (Finset.mem_filter.mp hp).2 with ⟨_, h1a, h2a, h12, hCol, hHS⟩
              have hEqR := primVec_collinear_rInfVec_eq h1a h2a hCol
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                h1a.symm, h2a.symm, h12, hCol, hEqR.symm ▸ hHS⟩
            exact le_trans (by exact_mod_cast hSubP)
              (band3CollinearPairs_le_24_sq_log hn3 hRB2 a Finset.univ Finset.univ)
          have hCardF : (F.card : ℝ) ≤ ∑ p ∈ Pairs,
              ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) := by
            have hSub : F ⊆ Pairs.biUnion (fun p => F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) := by
              intro f hf
              have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
              have hS0 := hG.2.2.1 j0
              simp only [bridgeExt, j0, Nat.mul_zero, Nat.zero_add, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega,
                show (1 : ℕ) ≠ 2 * r0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r0 by omega] at hS0
              have h01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
                have := congrArg Fin.val (hG.1 h); dsimp only at this; omega
              refine Finset.mem_biUnion.mpr ⟨(f ⟨0, by omega⟩, f ⟨1, by omega⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                  (hG.2.1 ⟨1, by omega⟩).2, (hG.2.1 ⟨0, by omega⟩).1, (hG.2.1 ⟨1, by omega⟩).1,
                  h01, hS0.1, hS0.2⟩,
                Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
            exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
          have hStep : (F.card : ℝ) ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
                (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) := by
            calc (F.card : ℝ)
                ≤ ∑ _p ∈ Pairs, (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) :=
                  le_trans hCardF (Finset.sum_le_sum fun p hp => hTailFib p.1 p.2 (Finset.mem_filter.mp hp).2.1)
              _ = (Pairs.card : ℝ) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) :=
                  mul_le_mul_of_nonneg_right hPairsCard (by positivity)
          have hPow24 : (24 : ℝ) ^ (r0 - 2) = 24 * (24 : ℝ) ^ (r1 - 2) := by
            have : r0 - 2 = (r1 - 2) + 1 := by omega
            rw [this, pow_succ]; ring
          have hPowLog : (Real.log (n : ℝ)) ^ r0 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ r1 := by
            rw [show r0 = r1 + 1 by omega, pow_succ]; ring
          have hPowN : (n : ℝ) ^ (2 * r0 - 2 - P_pin.card) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * r1 - 2 - P_tail.card) := by
            rw [hExpEq, pow_add]; ring
          rw [hPow24, hPowLog, hPowN]; linarith

/-- Base unlabelled scale `bridgeBaseScale` for an `ℓ`-triple unpinned path bridge (`Corollary 3.4`):
    `((n² * ln n)^ℓ / n²) * (∏_{i < 2*ℓ - 1} w_base(i))`, where `w_base(i) = 1/n` if placed else `qSl(cellOf i)`. -/
noncomputable def bridgeBaseScale {n : ℕ} (hn : 0 < n) (M_dir RB2 k ℓ : ℕ)
    (midPlaced : Fin ℓ → Bool) (cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell certScheduleBaseActual.R0) : ℝ :=
  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ ℓ / ((n : ℝ) ^ 2)) *
    ∏ i : Fin (2 * ℓ - 1),
      if bridgeIsPl midPlaced i then 1 / (n : ℝ)
      else concreteQSlCell hn M_dir RB2 k (cellOf i)

lemma bridgeBaseScale_pos {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 k ℓ : ℕ)
    (midPlaced : Fin ℓ → Bool) (cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell certScheduleBaseActual.R0) :
    0 < bridgeBaseScale (by omega : 0 < n) M_dir RB2 k ℓ midPlaced cellOf := by
  unfold bridgeBaseScale
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  refine mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)
  split_ifs
  · positivity
  · exact Real.exp_pos _

set_option maxHeartbeats 2400000 in
/-- **EXACT `preExtPsi` BOUND FOR UNPINNED PATH BRIDGES (`bridgeFamily_preExtPsi_le`)**:
    Splitting any proper pinned set `B ⊊ Fin (2 * ℓ - 1)` at its pinned internal junctions into
    `t = t_ge2 + t_1` segments and applying `card_geoSeg_pin_le` + `cor_unpinned_path_bridge_exponent`
    bounds `preExtPsi (bridgeFamily ...) wt ≤ n^{0.004 * certEps0} * bridgeBaseScale`! -/
theorem bridgeFamily_preExtPsi_le
    {n M_dir RB2 k ℓ : ℕ} (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2)
    (hLblk : certScheduleBaseActual.Lblk ≤ ℓ) (hMstk : ℓ ≤ certScheduleBaseActual.Mstk)
    {c_cell : ℝ} (hcCell : 0 < c_cell)
    (hTauSmall : (tauMax (4 * n ^ 2) : ℝ) ^ certScheduleBaseActual.Mstk ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0))
    (hConstSmall : (24 * max (8 / c_cell) 3) ^ (2 * certScheduleBaseActual.Mstk) ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0))
    {x₀ x_ℓ : Fin n × Fin n} (hx : x₀ ≠ x_ℓ)
    (midPlaced : Fin ℓ → Bool) (cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell certScheduleBaseActual.R0)
    (hQSlLo : ∀ i : Fin (2 * ℓ - 1), bridgeIsPl midPlaced i = false →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤
        concreteQSlCell (by omega : 0 < n) M_dir RB2 k (cellOf i)) :
    let hn : 0 < n := by omega
    let wt := concretePreExtSiteWt hn M_dir RB2 k c_cell (bridgeIsPl midPlaced)
    preExtPsi (bridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf) wt ≤
      ((n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k ℓ midPlaced cellOf := by
  intro hn wt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hLblkGe4 : 4 ≤ ℓ := by
    have h1 := certScheduleBaseActual.Lblk_ge_four_div_eps0
    rw [certScheduleBaseActual_eps0] at h1
    have h4 : (4 : ℝ) ≤ (certScheduleBaseActual.Lblk : ℝ) := le_trans (by unfold certEps0; norm_num) h1
    have h4N : 4 ≤ certScheduleBaseActual.Lblk := by exact_mod_cast h4
    omega
  -- Per-slot base weight `wBase i`:
  let wBase : Fin (2 * ℓ - 1) → ℝ := fun i =>
    if bridgeIsPl midPlaced i then 1 / (n : ℝ)
    else concreteQSlCell hn M_dir RB2 k (cellOf i)
  have hwBasePos : ∀ i, 0 < wBase i := fun i => by
    dsimp only [wBase]; split_ifs
    · positivity
    · exact Real.exp_pos _
  have hwBaseGeInvN : ∀ i, 1 / (n : ℝ) ≤ wBase i := fun i => by
    dsimp only [wBase]; split_ifs with h
    · exact le_rfl
    · have hQ := hQSlLo i (Bool.eq_false_iff.mpr h)
      have hInv : 1 / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ)) := by rw [one_div, Real.rpow_neg_one]
      rw [hInv]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hQ
  have hBaseGe1 : (1 : ℝ) ≤ bridgeBaseScale hn M_dir RB2 k ℓ midPlaced cellOf := by
    unfold bridgeBaseScale
    -- `∏ wBase i ≥ (1/n)^ℓ * (n^{-(1 - 0.96 ε₀)})^{ℓ - 1}`!
    have hProdGe : ((1 / (n : ℝ)) ^ ℓ) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (ℓ - 1) ≤
        ∏ i : Fin (2 * ℓ - 1), wBase i := by
      let evIdx : Finset (Fin (2 * ℓ - 1)) := Finset.univ.filter fun i => i.1 % 2 = 0
      let odIdx : Finset (Fin (2 * ℓ - 1)) := Finset.univ.filter fun i => i.1 % 2 = 1
      have hDisj : Disjoint evIdx odIdx := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
      have hUnion : evIdx ∪ odIdx = Finset.univ := by
        ext i; simp only [evIdx, odIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hCardEv : evIdx.card = ℓ := by
        have hEq : evIdx = (Finset.univ : Finset (Fin ℓ)).image (fun j : Fin ℓ => ⟨2 * j.1, by have := j.2; omega⟩) := by
          ext i; simp only [evIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨j, rfl⟩; dsimp only; omega
        rw [hEq, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
        simp
      have hCardOd : odIdx.card = ℓ - 1 := by
        have hTot := Finset.card_union_of_disjoint hDisj
        rw [hUnion, Finset.card_univ, Fintype.card_fin, hCardEv] at hTot; omega
      rw [← hUnion, Finset.prod_union hDisj]
      have hEv : (1 / (n : ℝ)) ^ ℓ ≤ ∏ i ∈ evIdx, wBase i := by
        calc (1 / (n : ℝ)) ^ ℓ = ∏ _i ∈ evIdx, (1 / (n : ℝ)) := by rw [Finset.prod_const, hCardEv]
          _ ≤ ∏ i ∈ evIdx, wBase i := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hwBaseGeInvN i)
      have hOd : ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (ℓ - 1) ≤ ∏ i ∈ odIdx, wBase i := by
        calc _ = ∏ _i ∈ odIdx, (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by rw [Finset.prod_const, hCardOd]
          _ ≤ ∏ i ∈ odIdx, wBase i := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => by
                have hMod : i.1 % 2 = 1 := (Finset.mem_filter.mp hi).2
                have hF : bridgeIsPl midPlaced i = false := by unfold bridgeIsPl; rw [dif_neg (by omega)]
                dsimp only [wBase]; rw [if_neg (by simp [hF])]; exact hQSlLo i hF)
      exact mul_le_mul hEv hOd (by positivity) (Finset.prod_nonneg fun i _ => (hwBasePos i).le)
    have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
    have hPowLog : (n : ℝ) ^ (2 * ℓ) ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ ℓ := by
      rw [mul_pow, ← pow_mul]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLog1)
    have hExpGe : (0 : ℝ) ≤ (2 * (ℓ : ℝ) - 2) - (ℓ : ℝ) - ((ℓ - 1 : ℕ) : ℝ) * (1 - (96 / 100 : ℝ) * certEps0) := by
      have hCast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
      rw [hCast]
      have hCeil : 4 / certEps0 ≤ (ℓ : ℝ) - 1 := by
        have hEqL : certScheduleBaseActual.Lblk = Nat.ceil (4 / certScheduleBaseActual.eps0) + 2 := rfl
        rw [certScheduleBaseActual_eps0] at hEqL
        have h2 : (Nat.ceil (4 / certEps0) : ℝ) + 2 ≤ (ℓ : ℝ) := by exact_mod_cast (hEqL ▸ hLblk)
        linarith [Nat.le_ceil (4 / certEps0)]
      have hProd : (96 / 100 : ℝ) * certEps0 * (4 / certEps0) ≤ (96 / 100 : ℝ) * certEps0 * ((ℓ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hCeil (by positivity)
      have hCancel : (96 / 100 : ℝ) * certEps0 * (4 / certEps0) = 384 / 100 := by
        field_simp [hEpsPos.ne']; norm_num
      linarith
    have hRpow : (1 : ℝ) ≤ ((n : ℝ) ^ (2 * ℓ) / (n : ℝ) ^ 2) *
        (((1 / (n : ℝ)) ^ ℓ) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (ℓ - 1)) := by
      have hEq : ((n : ℝ) ^ (2 * ℓ) / (n : ℝ) ^ 2) *
          (((1 / (n : ℝ)) ^ ℓ) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (ℓ - 1)) =
          (n : ℝ) ^ ((2 * (ℓ : ℝ) - 2) - (ℓ : ℝ) - ((ℓ - 1 : ℕ) : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [← Real.rpow_natCast (n : ℝ) (2 * ℓ), ← Real.rpow_natCast (n : ℝ) 2,
            one_div, inv_pow, ← Real.rpow_natCast (n : ℝ) ℓ, ← Real.rpow_neg hnPos.le,
            ← Real.rpow_natCast ((n : ℝ) ^ _) (ℓ - 1), ← Real.rpow_mul hnPos.le,
            ← Real.rpow_sub hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        congr 1; push_cast; ring
      rw [hEq]; exact Real.one_le_rpow hn1 hExpGe
    exact le_trans hRpow (mul_le_mul (div_le_div_of_nonneg_right hPowLog (by positivity)) hProdGe
      (by positivity) (by positivity))
  -- Now prove `preExtS ≤ n^{0.004 * certEps0} * bridgeBaseScale` for EVERY `B ⊊ Fin (2 * ℓ - 1)` and `ψ`!
  rw [preExtPsi_le_iff (by omega : 0 < 2 * ℓ - 1) _ _
    (le_trans hBaseGe1 (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow hn1 (by positivity))))]
  intro B _ ψ
  set F_B := (bridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf).filter
    fun f => ∀ i : {i : Fin (2 * ℓ - 1) // i ∈ B}, f i.1 = ψ i
  -- Per-vertex weight upper bound: `wt i z ≤ C_wt * wBase i` where `C_wt := max (8 / c_cell) 3 * n^{concretePreExtB2Exp}`!
  let C0_wt : ℝ := max (8 / c_cell) 3
  let C_wt : ℝ := C0_wt * ((n : ℝ) ^ concretePreExtB2Exp)
  have hC0Ge3 : 3 ≤ C0_wt := le_max_right _ _
  have hCwtGe1 : 1 ≤ C_wt := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ concretePreExtB2Exp := Real.one_le_rpow hn1 concretePreExtB2Exp_nonneg
    dsimp only [C_wt]; nlinarith
  have hWtLe : ∀ i : Fin (2 * ℓ - 1), ∀ z : Fin n × Fin n,
      z ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (cellOf i) →
      wt i z ≤ C_wt * wBase i := fun i z hz => by
    dsimp only [wt, wBase, C_wt, C0_wt]; unfold concretePreExtSiteWt
    split_ifs
    · have h1 : 8 / c_cell ≤ max (8 / c_cell) 3 := le_max_left _ _
      have hEq : ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ) =
          (8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp) * (1 / (n : ℝ)) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    · have hCell : paperRefinedCellOfPt hn certScheduleBaseActual.R0 M_dir z = cellOf i :=
        (Finset.mem_filter.mp hz).2
      rw [hCell]
      have h1 : (3 : ℝ) ≤ max (8 / c_cell) 3 := le_max_right _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.exp_pos _).le
  -- Bound `preExtS` by `(F_B.card : ℝ) * C_wt^{2 * ℓ - 1} * ∏_{i ∉ B} wBase i`!
  have hSLeCard : preExtS (bridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf) wt B ψ ≤
      (F_B.card : ℝ) * (C_wt ^ (2 * ℓ - 1) * ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) := by
    unfold preExtS
    calc ∑ f ∈ F_B, ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wt i (f i)
        ≤ ∑ _f ∈ F_B, (C_wt ^ (2 * ℓ - 1) * ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hCells := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
          calc ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wt i (f i)
              ≤ ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, (C_wt * wBase i) :=
                Finset.prod_le_prod₀ (fun i _ => concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell _ i _)
                  (fun i _ => hWtLe i (f i) (hCells i).2.2)
            _ = C_wt ^ ((Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B).card *
                  ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
            _ ≤ C_wt ^ (2 * ℓ - 1) * ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCwtGe1
                  (le_trans (Finset.card_le_univ _) (by simp))) (Finset.prod_nonneg fun i _ => (hwBasePos i).le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- If `F_B = ∅`, done immediately!
  by_cases hEmp : F_B = ∅
  · have h0 : preExtS (bridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf) wt B ψ = 0 := by
      unfold preExtS; change ∑ f ∈ F_B, _ = 0; rw [hEmp, Finset.sum_empty]
    rw [h0]; positivity
  -- Otherwise pick a witness `f₀ ∈ F_B` and partition `{0, ..., ℓ}` at pinned internal junctions `J_B`!
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
  -- List of sorted boundary indices `0 = b_0 < b_1 < ... < b_t = ℓ`:
  let bSet : Finset ℕ := insert 0 (insert ℓ
    (((Finset.range (ℓ - 1)).filter fun q =>
      ∃ h : 2 * q + 1 < 2 * ℓ - 1, (⟨2 * q + 1, h⟩ : Fin (2 * ℓ - 1)) ∈ B).image (· + 1)))
  let bList : List ℕ := bSet.sort (· ≤ ·)
  have hbSetCard : 2 ≤ bSet.card := by
    have hSub : ({0, ℓ} : Finset ℕ) ⊆ bSet := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx0 | hxL
      · rw [hx0]; exact Finset.mem_insert_self 0 _
      · rw [hxL]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ℓ _)
    exact le_trans (by simp [show (0 : ℕ) ≠ ℓ by omega]) (Finset.card_le_card hSub)
  set t : ℕ := bSet.card - 1
  have htGe1 : 1 ≤ t := by omega
  have hbLen : bList.length = t + 1 := by dsimp only [bList, t]; rw [Finset.length_sort]; omega
  let bIdx (a : ℕ) : ℕ := bList.getD a 0
  have hbSorted : bList.Pairwise (· < ·) := by
    have hLe := Finset.pairwise_sort bSet (· ≤ ·)
    have hNd := bSet.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hLe i j hi hj hij)
        (List.pairwise_iff_getElem.mp hNd i j hi hj hij)
  have hbMem : ∀ a ≤ t, bIdx a ∈ bSet := fun a ha => by
    have hLt : a < bList.length := by omega
    dsimp only [bIdx]; rw [List.getD_eq_getElem _ _ hLt]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hLt)
  have hbStrict : ∀ {a₁ a₂ : ℕ}, a₁ < a₂ → a₂ ≤ t → bIdx a₁ < bIdx a₂ := fun {a₁ a₂} h12 h2 => by
    have hLt1 : a₁ < bList.length := by omega
    have hLt2 : a₂ < bList.length := by omega
    dsimp only [bIdx]
    rw [List.getD_eq_getElem _ _ hLt1, List.getD_eq_getElem _ _ hLt2]
    exact List.pairwise_iff_getElem.mp hbSorted a₁ a₂ hLt1 hLt2 h12
  have hbLeL : ∀ x ∈ bSet, x ≤ ℓ := fun x hx => by
    simp only [bSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with rfl | rfl | ⟨q, ⟨hq, _⟩, rfl⟩ <;> omega
  have hb0 : bIdx 0 = 0 := by
    have h0Mem : 0 ∈ bSet := Finset.mem_insert_self 0 _
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr h0Mem)
    change idx < bList.length at hidx; change bList[idx] = 0 at hEq
    have : idx = 0 := by
      by_contra hne
      have hLt := List.pairwise_iff_getElem.mp hbSorted 0 idx (by omega) hidx (by omega)
      omega
    subst this; dsimp only [bIdx]; rwa [List.getD_eq_getElem _ _ hidx]
  have hbT : bIdx t = ℓ := by
    have hLMem : ℓ ∈ bSet := Finset.mem_insert_of_mem (Finset.mem_insert_self ℓ _)
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hLMem)
    change idx < bList.length at hidx; change bList[idx] = ℓ at hEq
    have : idx = t := by
      by_contra hne
      have hLt := List.pairwise_iff_getElem.mp hbSorted idx t hidx (by omega) (by omega)
      have hLe := hbLeL (bIdx t) (hbMem t le_rfl)
      dsimp only [bIdx] at hLe; rw [List.getD_eq_getElem _ _ (by omega)] at hLe
      omega
    subst this; dsimp only [bIdx]; rwa [List.getD_eq_getElem _ _ hidx]
  -- Segment lengths `segLen a := bIdx (a + 1) - bIdx a ≥ 1` sum to `ℓ`!
  let segLen (a : Fin t) : ℕ := bIdx (a.1 + 1) - bIdx a.1
  have hSegPos : ∀ a : Fin t, 1 ≤ segLen a := fun a => by
    have := hbStrict (Nat.lt_add_one a.1) a.2; dsimp only [segLen]; omega
  have hSumSeg : ∑ a : Fin t, segLen a = ℓ := by
    have hTele : ∀ m ≤ t, ∑ a ∈ Finset.range m, (bIdx (a + 1) - bIdx a) = bIdx m := by
      intro m
      induction m with
      | zero => intro _; simp [hb0]
      | succ m' ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have := hbStrict (Nat.lt_add_one m') hm; omega
    calc ∑ a : Fin t, segLen a = ∑ a ∈ Finset.range t, (bIdx (a + 1) - bIdx a) :=
          Fin.sum_univ_eq_sum_range (fun a => bIdx (a + 1) - bIdx a) t
      _ = bIdx t := hTele t le_rfl
      _ = ℓ := hbT
  -- Partition `Fin t` into `t_ge2` (`segLen a ≥ 2`) and `t_1` (`segLen a = 1`):
  let SegGe2 : Finset (Fin t) := Finset.univ.filter fun a => 2 ≤ segLen a
  let Seg1 : Finset (Fin t) := Finset.univ.filter fun a => segLen a = 1
  have hSegDisj : Disjoint SegGe2 Seg1 := Finset.disjoint_filter.mpr fun a _ h1 h2 => by omega
  have hSegUnion : SegGe2 ∪ Seg1 = Finset.univ := by
    ext a; simp only [SegGe2, Seg1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hSegPos a; omega
  have hTAdd : SegGe2.card + Seg1.card = t := by
    rw [← Finset.card_union_of_disjoint hSegDisj, hSegUnion, Finset.card_univ, Fintype.card_fin]
  -- For EVERY `a : Fin t`, the fixed endpoints `ptB a := bridgeExt x₀ x_ℓ f₀ ⟨2 * bIdx a, ...⟩` are fixed across ALL `f ∈ F_B`!
  have hbFixed : ∀ (a : ℕ) (ha : a ≤ t) (f : Fin (2 * ℓ - 1) → Fin n × Fin n), f ∈ F_B →
      bridgeExt x₀ x_ℓ f ⟨2 * bIdx a, by have := hbLeL _ (hbMem a ha); omega⟩ =
      bridgeExt x₀ x_ℓ f₀ ⟨2 * bIdx a, by have := hbLeL _ (hbMem a ha); omega⟩ := by
    intro a ha f hf
    by_cases ha0 : a = 0
    · subst ha0; simp [bridgeExt, hb0]
    · by_cases haT : a = t
      · subst haT; simp [bridgeExt, hbT]
      · have hMemB := hbMem a ha
        have hGt0 : 0 < bIdx a := by rw [← hb0]; exact hbStrict (by omega) ha
        have hLtL : bIdx a < ℓ := by rw [← hbT]; exact hbStrict (by omega) le_rfl
        simp only [bSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hMemB
        have hInB : (⟨2 * bIdx a - 1, by omega⟩ : Fin (2 * ℓ - 1)) ∈ B := by
          rcases hMemB with h0 | hL | ⟨q, ⟨hq, h, hqB⟩, hqEq⟩
          · omega
          · omega
          · convert hqB using 1; exact Fin.ext (by dsimp only; omega)
        unfold bridgeExt
        simp only [show 2 * bIdx a ≠ 0 by omega, show 2 * bIdx a ≠ 2 * ℓ by omega, ↓reduceDIte]
        exact ((Finset.mem_filter.mp hf).2 ⟨⟨2 * bIdx a - 1, by omega⟩, hInB⟩).trans
          ((Finset.mem_filter.mp hf₀).2 ⟨⟨2 * bIdx a - 1, by omega⟩, hInB⟩).symm
  -- Also count pinned middle vertices `P_pin a` per segment `a : Fin t` and verify `∑ |P_pin a| + (t - 1) = B.card`!
  let P_seg (a : Fin t) : Finset (Fin (segLen a)) :=
    Finset.univ.filter fun j => (⟨2 * (bIdx a.1 + j.1), by
      have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j.2; dsimp only [segLen] at this; omega⟩ : Fin (2 * ℓ - 1)) ∈ B
  let B_junc : Finset (Fin (2 * ℓ - 1)) := B.filter fun i => i.1 % 2 = 1
  let B_mid : Finset (Fin (2 * ℓ - 1)) := B.filter fun i => i.1 % 2 = 0
  have hBCardJunc : B_junc.card = t - 1 := by
    have hMap : bSet = insert 0 (insert ℓ (B_junc.image fun i => i.1 / 2 + 1)) := by
      ext x; simp only [bSet, B_junc, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (rfl | rfl | ⟨q, ⟨hq, h, hqB⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨⟨2 * q + 1, h⟩, ⟨hqB, by dsimp only; omega⟩, by dsimp only; omega⟩)
      · rintro (rfl | rfl | ⟨i, ⟨hiB, hiOdd⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨i.1 / 2, ⟨by have := i.2; omega, by have := i.2; omega, ?_⟩, rfl⟩)
          convert hiB using 1; exact Fin.ext (by dsimp only; omega)
    have hInjJ : Set.InjOn (fun i : Fin (2 * ℓ - 1) => i.1 / 2 + 1) (B_junc : Set _) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      dsimp only at hEq; exact Fin.ext (by omega)
    have hNot0 : (0 : ℕ) ∉ insert ℓ (B_junc.image fun i => i.1 / 2 + 1) := by
      simp only [Finset.mem_insert, Finset.mem_image]; push Not
      exact ⟨by omega, fun _ _ => by omega⟩
    have hNotL : ℓ ∉ B_junc.image (fun i : Fin (2 * ℓ - 1) => i.1 / 2 + 1) := by
      simp only [Finset.mem_image]; push Not; intro i hi; have := (Finset.mem_filter.mp hi).2; omega
    have hC := congrArg Finset.card hMap
    rw [Finset.card_insert_of_notMem hNot0, Finset.card_insert_of_notMem hNotL,
        Finset.card_image_of_injOn hInjJ] at hC
    dsimp only [t]; omega
  -- Product injection of `F_B` into `∏ a : Fin t, SegFam a`!
  let segEnd (a : ℕ) (ha : a ≤ t) : Fin n × Fin n :=
    bridgeExt x₀ x_ℓ f₀ ⟨2 * bIdx a, by have := hbLeL _ (hbMem a ha); omega⟩
  have hSegEndNe : ∀ a : Fin t, segEnd a.1 (le_of_lt a.2) ≠ segEnd (a.1 + 1) a.2 := fun a => by
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hLt := hbStrict (Nat.lt_add_one a.1) a.2
    have hL1 := hbLeL _ (hbMem a.1 (le_of_lt a.2))
    have hL2 := hbLeL _ (hbMem (a.1 + 1) a.2)
    unfold segEnd bridgeExt
    by_cases h1 : 2 * bIdx a.1 = 0
    · by_cases h2 : 2 * bIdx (a.1 + 1) = 2 * ℓ
      · rw [dif_pos h1, dif_neg (by omega : 2 * bIdx (a.1 + 1) ≠ 0), dif_pos h2]; exact hx
      · rw [dif_pos h1, dif_neg (by omega : 2 * bIdx (a.1 + 1) ≠ 0), dif_neg h2]
        exact (hG0.2.1 _).1.symm
    · have h1L : 2 * bIdx a.1 ≠ 2 * ℓ := by omega
      have h20 : 2 * bIdx (a.1 + 1) ≠ 0 := by omega
      by_cases h2 : 2 * bIdx (a.1 + 1) = 2 * ℓ
      · rw [dif_neg h1, dif_neg h1L, dif_neg h20, dif_pos h2]
        exact (hG0.2.1 _).2.1
      · rw [dif_neg h1, dif_neg h1L, dif_neg h20, dif_neg h2]
        intro hEq; have := congrArg Fin.val (hG0.1 hEq); dsimp only at this; omega
  let SegFam (a : Fin t) : Finset (Fin (2 * segLen a - 1) → Fin n × Fin n) :=
    (geoSegFamily RB2 (segLen a) (segEnd a.1 (le_of_lt a.2)) (segEnd (a.1 + 1) a.2)).filter fun g =>
      ∀ j ∈ P_seg a, g ⟨2 * j.1, by have := j.2; omega⟩ =
        f₀ ⟨2 * (bIdx a.1 + j.1), by have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j.2; dsimp only [segLen] at this; omega⟩
  have hFBCardLe : F_B.card ≤ ∏ a : Fin t, (SegFam a).card := by
    let splitMap : (Fin (2 * ℓ - 1) → Fin n × Fin n) → (∀ a : Fin t, Fin (2 * segLen a - 1) → Fin n × Fin n) :=
      fun f a i => f ⟨2 * bIdx a.1 + i.1, by
        have := hbLeL _ (hbMem (a.1 + 1) a.2); have := i.2; dsimp only [segLen] at this; omega⟩
    have hInj : Set.InjOn splitMap (F_B : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq; funext i
      -- Either `i` is a pinned junction `2 * bIdx a - 1` (`1 ≤ a < t`) or lies inside some segment `a : Fin t`!
      by_cases hJ : ∃ a : ℕ, 0 < a ∧ a < t ∧ i.1 = 2 * bIdx a - 1
      · rcases hJ with ⟨a, ha0, haT, hiEq⟩
        have hF1 := hbFixed a (le_of_lt haT) f₁ hf₁
        have hF2 := hbFixed a (le_of_lt haT) f₂ hf₂
        have hEqExt := hF1.trans hF2.symm
        have hGt0 : 0 < bIdx a := by rw [← hb0]; exact hbStrict ha0 (le_of_lt haT)
        have hLtL : bIdx a < ℓ := by rw [← hbT]; exact hbStrict haT le_rfl
        unfold bridgeExt at hEqExt
        simp only [show 2 * bIdx a ≠ 0 by omega, show 2 * bIdx a ≠ 2 * ℓ by omega, ↓reduceDIte] at hEqExt
        have hIdx : (⟨2 * bIdx a - 1, by omega⟩ : Fin (2 * ℓ - 1)) = i := Fin.ext hiEq.symm
        rwa [hIdx] at hEqExt
      · -- Find the unique `a : Fin t` with `2 * bIdx a ≤ i.1 < 2 * bIdx (a + 1) - 1`!
        let validA := (Finset.univ : Finset (Fin t)).filter fun a => 2 * bIdx a.1 ≤ i.1
        have h0Mem : (⟨0, htGe1⟩ : Fin t) ∈ validA :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb0]; omega⟩
        set a₀ := validA.max' ⟨⟨0, htGe1⟩, h0Mem⟩
        have ha₀Lo : 2 * bIdx a₀.1 ≤ i.1 := (Finset.mem_filter.mp (Finset.max'_mem validA _)).2
        have ha₀Hi : i.1 < 2 * bIdx (a₀.1 + 1) - 1 := by
          by_cases hLast : a₀.1 + 1 = t
          · rw [hLast, hbT]; omega
          · have hLtT : a₀.1 + 1 < t := by omega
            have hNotMem : (⟨a₀.1 + 1, hLtT⟩ : Fin t) ∉ validA := fun hIn => by
              have hLe := Finset.le_max' validA ⟨a₀.1 + 1, hLtT⟩ hIn
              exact Nat.not_succ_le_self a₀.1 (Fin.le_iff_val_le_val.mp hLe)
            have hLt2 : i.1 < 2 * bIdx (a₀.1 + 1) := by
              by_contra hGe; exact hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            have hNe : i.1 ≠ 2 * bIdx (a₀.1 + 1) - 1 := fun hEq => hJ ⟨a₀.1 + 1, by omega, hLtT, hEq⟩
            omega
        have hEqSeg := congrFun (congrFun hEq a₀) ⟨i.1 - 2 * bIdx a₀.1, by dsimp only [segLen]; omega⟩
        dsimp only [splitMap] at hEqSeg
        have hIdx : (⟨2 * bIdx a₀.1 + (i.1 - 2 * bIdx a₀.1), by
          have := hbLeL _ (hbMem (a₀.1 + 1) a₀.2); omega⟩ : Fin (2 * ℓ - 1)) = i := Fin.ext (by dsimp only; omega)
        rwa [hIdx] at hEqSeg
    have hImgSub : F_B.image splitMap ⊆ Fintype.piFinset SegFam := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      rw [Fintype.mem_piFinset]
      intro a
      have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hExtEq : ∀ (mIdx : ℕ) (hm : mIdx < 2 * segLen a + 1),
          bridgeExt (segEnd a.1 (le_of_lt a.2)) (segEnd (a.1 + 1) a.2) (splitMap f a) ⟨mIdx, hm⟩ =
          bridgeExt x₀ x_ℓ f ⟨2 * bIdx a.1 + mIdx, by
            have := hbLeL _ (hbMem (a.1 + 1) a.2); have := hbStrict (Nat.lt_add_one a.1) a.2; dsimp only [segLen] at hm; omega⟩ := by
        intro mIdx hm
        unfold bridgeExt splitMap
        by_cases hm0 : mIdx = 0
        · subst hm0; simp only [↓reduceDIte, add_zero]
          exact (hbFixed a.1 (le_of_lt a.2) f hf).symm
        · by_cases hmL : mIdx = 2 * segLen a
          · subst hmL
            have hPos := hSegPos a
            simp only [show 2 * segLen a ≠ 0 by omega, ↓reduceDIte]
            have hSum : 2 * bIdx a.1 + 2 * segLen a = 2 * bIdx (a.1 + 1) := by
              have := hbStrict (Nat.lt_add_one a.1) a.2; dsimp only [segLen]; omega
            have hFix := (hbFixed (a.1 + 1) a.2 f hf).symm
            have hIdxEq : (⟨2 * bIdx (a.1 + 1), by have := hbLeL _ (hbMem (a.1 + 1) a.2); omega⟩ : Fin (2 * ℓ + 1)) =
                ⟨2 * bIdx a.1 + 2 * segLen a, by
                  have := hbLeL _ (hbMem (a.1 + 1) a.2); have := hbStrict (Nat.lt_add_one a.1) a.2; dsimp only [segLen]; omega⟩ :=
              Fin.ext hSum.symm
            exact hFix.trans (congrArg (bridgeExt x₀ x_ℓ f) hIdxEq)
          · simp only [hm0, hmL, ↓reduceDIte]
            have hNe0 : 2 * bIdx a.1 + mIdx ≠ 0 := by omega
            have hNeL : 2 * bIdx a.1 + mIdx ≠ 2 * ℓ := by
              have := hbLeL _ (hbMem (a.1 + 1) a.2); have := hbStrict (Nat.lt_add_one a.1) a.2; dsimp only [segLen] at hm hmL; omega
            simp only [hNe0, hNeL, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i₁ i₂ hEq
        have := congrArg Fin.val (hG.1 hEq); dsimp at this; exact Fin.ext (by omega)
      · intro i
        have hEndL := hbFixed a.1 (le_of_lt a.2) f hf
        have hEndR := hbFixed (a.1 + 1) a.2 f hf
        constructor
        · intro hEq
          have hEq' : f ⟨2 * bIdx a.1 + i.1, by have := hbLeL _ (hbMem (a.1 + 1) a.2); have := i.2; dsimp only [segLen] at this; omega⟩ =
              bridgeExt x₀ x_ℓ f ⟨2 * bIdx a.1, by have := hbLeL _ (hbMem a.1 (le_of_lt a.2)); omega⟩ :=
            hEq.trans hEndL.symm
          unfold bridgeExt at hEq'
          by_cases h0 : 2 * bIdx a.1 = 0
          · simp only [h0, ↓reduceDIte] at hEq'; exact (hG.2.1 _).1 hEq'
          · have hL : 2 * bIdx a.1 ≠ 2 * ℓ := by
              have := hbStrict (Nat.lt_add_one a.1) a.2; have := hbLeL _ (hbMem (a.1 + 1) a.2); omega
            rw [dif_neg h0, dif_neg hL] at hEq'
            have := congrArg Fin.val (hG.1 hEq'); dsimp only at this; omega
        · intro hEq
          have hEq' : f ⟨2 * bIdx a.1 + i.1, by have := hbLeL _ (hbMem (a.1 + 1) a.2); have := i.2; dsimp only [segLen] at this; omega⟩ =
              bridgeExt x₀ x_ℓ f ⟨2 * bIdx (a.1 + 1), by have := hbLeL _ (hbMem (a.1 + 1) a.2); omega⟩ :=
            hEq.trans hEndR.symm
          unfold bridgeExt at hEq'
          have h0 : 2 * bIdx (a.1 + 1) ≠ 0 := by
            have := hbStrict (Nat.lt_add_one a.1) a.2; omega
          by_cases hL : 2 * bIdx (a.1 + 1) = 2 * ℓ
          · rw [dif_neg h0, dif_pos hL] at hEq'; exact (hG.2.1 _).2.1 hEq'
          · rw [dif_neg h0, dif_neg hL] at hEq'
            have := congrArg Fin.val (hG.1 hEq'); dsimp only at this; have := i.2; dsimp only [segLen] at this; omega
      · intro j
        have hjB : bIdx a.1 + j.1 < ℓ := by
          have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j.2; dsimp only [segLen] at this; omega
        have hS := hG.2.2.1 ⟨bIdx a.1 + j.1, hjB⟩
        rw [hExtEq (2 * j.1) (by omega), hExtEq (2 * j.1 + 1) (by omega), hExtEq (2 * j.1 + 2) (by omega)]
        have hI0 : (⟨2 * (bIdx a.1 + j.1), by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + 2 * j.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hI1 : (⟨2 * (bIdx a.1 + j.1) + 1, by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + (2 * j.1 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hI2 : (⟨2 * (bIdx a.1 + j.1) + 2, by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + (2 * j.1 + 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only at hS
        rw [hI0, hI1, hI2] at hS
        exact hS
      · intro j₁ j₂ hne
        have hj1B : bIdx a.1 + j₁.1 < ℓ := by
          have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j₁.2; dsimp only [segLen] at this; omega
        have hj2B : bIdx a.1 + j₂.1 < ℓ := by
          have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j₂.2; dsimp only [segLen] at this; omega
        have hS := hG.2.2.2 ⟨bIdx a.1 + j₁.1, hj1B⟩ ⟨bIdx a.1 + j₂.1, hj2B⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        rw [hExtEq (2 * j₁.1) (by omega), hExtEq (2 * j₁.1 + 2) (by omega),
            hExtEq (2 * j₂.1) (by omega), hExtEq (2 * j₂.1 + 2) (by omega)]
        have hI10 : (⟨2 * (bIdx a.1 + j₁.1), by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + 2 * j₁.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hI12 : (⟨2 * (bIdx a.1 + j₁.1) + 2, by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + (2 * j₁.1 + 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hI20 : (⟨2 * (bIdx a.1 + j₂.1), by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + 2 * j₂.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hI22 : (⟨2 * (bIdx a.1 + j₂.1) + 2, by omega⟩ : Fin (2 * ℓ + 1)) =
            ⟨2 * bIdx a.1 + (2 * j₂.1 + 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only at hS
        rw [hI10, hI12, hI20, hI22] at hS
        exact hS
      · intro j hj
        have hInB := (Finset.mem_filter.mp hj).2
        dsimp only [splitMap]
        have hEq1 := (Finset.mem_filter.mp hf).2 ⟨_, hInB⟩
        have hEq2 := (Finset.mem_filter.mp hf₀).2 ⟨_, hInB⟩
        have hIdx : (⟨2 * bIdx a.1 + 2 * j.1, by have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j.2; dsimp only [segLen] at this; omega⟩ : Fin (2 * ℓ - 1)) =
            ⟨2 * (bIdx a.1 + j.1), by have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j.2; dsimp only [segLen] at this; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hIdx]; exact hEq1.trans hEq2.symm
    rw [← Finset.card_image_of_injOn hInj]
    exact le_trans (Finset.card_le_card hImgSub) (by rw [Fintype.card_piFinset])
  -- Bound `∏ a : Fin t, (SegFam a).card` using `card_geoSeg_pin_le`:
  have hSumPin : ∑ a : Fin t, (P_seg a).card = B_mid.card := by
    let mapM : (Σ a : Fin t, {j : Fin (segLen a) // j ∈ P_seg a}) → Fin (2 * ℓ - 1) :=
      fun p => ⟨2 * (bIdx p.1.1 + p.2.1.1), by
        have := hbLeL _ (hbMem (p.1.1 + 1) p.1.2); have := p.2.1.2; dsimp only [segLen] at this; omega⟩
    have hBij : Finset.univ.image mapM = B_mid := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, B_mid, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, ⟨j, hj⟩⟩, rfl⟩
        exact ⟨(Finset.mem_filter.mp hj).2, by dsimp [mapM]; omega⟩
      · rintro ⟨hiB, hiEv⟩
        let validA := (Finset.univ : Finset (Fin t)).filter fun a => bIdx a.1 ≤ i.1 / 2
        have h0Mem : (⟨0, htGe1⟩ : Fin t) ∈ validA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb0]; omega⟩
        set a₀ := validA.max' ⟨⟨0, htGe1⟩, h0Mem⟩
        have ha₀Lo : bIdx a₀.1 ≤ i.1 / 2 := (Finset.mem_filter.mp (Finset.max'_mem validA _)).2
        have ha₀Hi : i.1 / 2 < bIdx (a₀.1 + 1) := by
          by_cases hLast : a₀.1 + 1 = t
          · rw [hLast, hbT]; omega
          · have hNotMem : (⟨a₀.1 + 1, by omega⟩ : Fin t) ∉ validA := fun hIn => by
              have hLe := Finset.le_max' validA ⟨a₀.1 + 1, by omega⟩ hIn
              exact Nat.not_succ_le_self a₀.1 (Fin.le_iff_val_le_val.mp hLe)
            by_contra hGe; exact hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        let j₀ : Fin (segLen a₀) := ⟨i.1 / 2 - bIdx a₀.1, by dsimp only [segLen]; omega⟩
        have hj₀Mem : j₀ ∈ P_seg a₀ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          convert hiB using 1; exact Fin.ext (by dsimp [j₀]; omega)
        exact ⟨⟨a₀, ⟨j₀, hj₀Mem⟩⟩, Fin.ext (by dsimp [mapM, j₀]; omega)⟩
    have hInjM : Function.Injective mapM := by
      rintro ⟨a₁, ⟨j₁, _⟩⟩ ⟨a₂, ⟨j₂, _⟩⟩ hEq
      have hVal : bIdx a₁.1 + j₁.1 = bIdx a₂.1 + j₂.1 := by
        have := congrArg Fin.val hEq; dsimp [mapM] at this; omega
      have haEq : a₁ = a₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 := hbStrict hlt (le_of_lt a₂.2)
          have h2 : bIdx (a₁.1 + 1) ≤ bIdx a₂.1 := by
            by_cases hE : a₁.1 + 1 = a₂.1
            · rw [hE]
            · exact (hbStrict (by omega) (le_of_lt a₂.2)).le
          have := j₁.2; dsimp only [segLen] at this; omega
        · have h2 : bIdx (a₂.1 + 1) ≤ bIdx a₁.1 := by
            by_cases hE : a₂.1 + 1 = a₁.1
            · rw [hE]
            · exact (hbStrict (by omega) (le_of_lt a₁.2)).le
          have := j₂.2; dsimp only [segLen] at this; omega
      subst haEq; congr 1; exact Subtype.ext (Fin.ext (by dsimp only; omega))
    rw [← hBij, Finset.card_image_of_injective _ hInjM, Finset.card_univ, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun a _ => (Fintype.card_coe (P_seg a)).symm
  -- Assemble the `F_B.card` bound across `Seg1` and `SegGe2`!
  -- Key numerical bound: `16000 ≤ 24^4` (`r ≥ 2 → 16000 * 24^{r - 2} ≤ 24^{2r}`), `3 ≤ 24^2` (`r = 1`),
  -- so `∏_a (...) ≤ 24^{2 * ℓ} * (tauMax (4 n²))^{SegGe2.card} * (ln n)^ℓ * n^{2ℓ - 2 SegGe2 - Seg1 - B_mid}`!
  have hFBReal : (F_B.card : ℝ) ≤
      ((24 : ℝ) ^ (2 * ℓ) * (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card * (Real.log (n : ℝ)) ^ ℓ) *
      ((n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card)) := by
    have hEach : ∀ a : Fin t, ((SegFam a).card : ℝ) ≤
        if segLen a = 1 then
          (24 : ℝ) ^ (2 * segLen a) * ((n : ℝ) ^ (1 - (P_seg a).card))
        else
          (24 : ℝ) ^ (2 * segLen a) * (tauMax (4 * n ^ 2) : ℝ) *
            (Real.log (n : ℝ)) ^ (segLen a) * ((n : ℝ) ^ (2 * segLen a - 2 - (P_seg a).card)) := fun a => by
      have h0 := card_geoSeg_pin_le hn8 hRB2 (segLen a) (hSegPos a)
        (segEnd a.1 (le_of_lt a.2)) (segEnd (a.1 + 1) a.2) (hSegEndNe a) (P_seg a)
        (fun j => f₀ ⟨2 * (bIdx a.1 + j.1), by have := hbLeL _ (hbMem (a.1 + 1) a.2); have := j.2; dsimp only [segLen] at this; omega⟩)
      by_cases h1 : segLen a = 1
      · rw [if_pos h1] at h0 ⊢
        have h3Le : (3 : ℝ) ≤ (24 : ℝ) ^ (2 * segLen a) := by rw [h1]; norm_num
        exact le_trans h0 (mul_le_mul_of_nonneg_right h3Le (by positivity))
      · rw [if_neg h1] at h0 ⊢
        have hr2 : 2 ≤ segLen a := by have := hSegPos a; omega
        have hCLe : 16000 * (24 : ℝ) ^ (segLen a - 2) ≤ (24 : ℝ) ^ (2 * segLen a) := by
          have h16 : (16000 : ℝ) ≤ (24 : ℝ) ^ 4 := by norm_num
          have hExp : 4 + (segLen a - 2) ≤ 2 * segLen a := by omega
          calc 16000 * (24 : ℝ) ^ (segLen a - 2)
              ≤ (24 : ℝ) ^ 4 * (24 : ℝ) ^ (segLen a - 2) := mul_le_mul_of_nonneg_right h16 (by positivity)
            _ = (24 : ℝ) ^ (4 + (segLen a - 2)) := (pow_add _ _ _).symm
            _ ≤ (24 : ℝ) ^ (2 * segLen a) := pow_le_pow_right₀ (by norm_num) hExp
        exact le_trans h0 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (Nat.cast_nonneg _)) (by positivity)) (by positivity))
    have hProdCast : (F_B.card : ℝ) ≤ ∏ a : Fin t, ((SegFam a).card : ℝ) := by exact_mod_cast hFBCardLe
    rw [← hSegUnion, Finset.prod_union hSegDisj] at hProdCast
    have hP1 : ∏ a ∈ Seg1, ((SegFam a).card : ℝ) ≤
        (24 : ℝ) ^ (∑ a ∈ Seg1, 2 * segLen a) * ∏ a ∈ Seg1, (n : ℝ) ^ (1 - (P_seg a).card) := by
      calc _ ≤ ∏ a ∈ Seg1, ((24 : ℝ) ^ (2 * segLen a) * (n : ℝ) ^ (1 - (P_seg a).card)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a ha => by
              have h1 := hEach a; rw [if_pos (Finset.mem_filter.mp ha).2] at h1; exact h1)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hP2 : ∏ a ∈ SegGe2, ((SegFam a).card : ℝ) ≤
        (24 : ℝ) ^ (∑ a ∈ SegGe2, 2 * segLen a) *
        (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card * (Real.log (n : ℝ)) ^ (∑ a ∈ SegGe2, segLen a) *
        ∏ a ∈ SegGe2, (n : ℝ) ^ (2 * segLen a - 2 - (P_seg a).card) := by
      calc _ ≤ ∏ a ∈ SegGe2, ((24 : ℝ) ^ (2 * segLen a) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ (segLen a) * (n : ℝ) ^ (2 * segLen a - 2 - (P_seg a).card)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a ha => by
              have h1 := hEach a; have h2 := (Finset.mem_filter.mp ha).2
              rw [if_neg (by omega)] at h1; exact h1)
        _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hSumAll : ∑ a ∈ SegGe2, segLen a + ∑ a ∈ Seg1, segLen a = ℓ := by
      rw [← Finset.sum_union hSegDisj, hSegUnion, hSumSeg]
    have hPinAll : ∑ a ∈ SegGe2, (P_seg a).card + ∑ a ∈ Seg1, (P_seg a).card = B_mid.card := by
      rw [← Finset.sum_union hSegDisj, hSegUnion, hSumPin]
    have hExpN : (∑ a ∈ SegGe2, (2 * segLen a - 2 - (P_seg a).card)) +
        (∑ a ∈ Seg1, (1 - (P_seg a).card)) = 2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card := by
      have hPinLe : ∀ a : Fin t, (P_seg a).card ≤ segLen a := fun a =>
        le_trans (Finset.card_le_univ _) (by simp)
      have hZ : ∀ a ∈ SegGe2, ((2 * segLen a - 2 - (P_seg a).card : ℕ) : ℤ) =
          2 * (segLen a : ℤ) - 2 - ((P_seg a).card : ℤ) := fun a ha => by
        have := (Finset.mem_filter.mp ha).2; have := hPinLe a; omega
      have hZ1 : ∀ a ∈ Seg1, ((1 - (P_seg a).card : ℕ) : ℤ) =
          2 * (segLen a : ℤ) - 1 - ((P_seg a).card : ℤ) := fun a ha => by
        have := (Finset.mem_filter.mp ha).2; have := hPinLe a; omega
      have hGeSub : 2 * SegGe2.card + Seg1.card + B_mid.card ≤ 2 * ℓ := by
        have h1 : 2 * SegGe2.card ≤ ∑ a ∈ SegGe2, (2 * segLen a - (P_seg a).card) := by
          calc 2 * SegGe2.card = ∑ _a ∈ SegGe2, 2 := by simp [mul_comm]
            _ ≤ ∑ a ∈ SegGe2, (2 * segLen a - (P_seg a).card) := Finset.sum_le_sum fun a ha => by
                have := (Finset.mem_filter.mp ha).2; have := hPinLe a; omega
        have h2 : Seg1.card ≤ ∑ a ∈ Seg1, (2 * segLen a - (P_seg a).card) := by
          calc Seg1.card = ∑ _a ∈ Seg1, 1 := by simp
            _ ≤ ∑ a ∈ Seg1, (2 * segLen a - (P_seg a).card) := Finset.sum_le_sum fun a ha => by
                have := (Finset.mem_filter.mp ha).2; have := hPinLe a; omega
        have hZTot : (((∑ a ∈ SegGe2, (2 * segLen a - (P_seg a).card)) +
            (∑ a ∈ Seg1, (2 * segLen a - (P_seg a).card)) : ℕ) : ℤ) =
            2 * (ℓ : ℤ) - (B_mid.card : ℤ) := by
          have hA : ∀ a : Fin t, ((2 * segLen a - (P_seg a).card : ℕ) : ℤ) =
              2 * (segLen a : ℤ) - ((P_seg a).card : ℤ) := fun a => by have := hPinLe a; omega
          have h1' : (∑ a ∈ SegGe2, ((2 * segLen a - (P_seg a).card : ℕ) : ℤ)) =
              2 * (∑ a ∈ SegGe2, (segLen a : ℤ)) - ∑ a ∈ SegGe2, ((P_seg a).card : ℤ) := by
            simp_rw [hA, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h2' : (∑ a ∈ Seg1, ((2 * segLen a - (P_seg a).card : ℕ) : ℤ)) =
              2 * (∑ a ∈ Seg1, (segLen a : ℤ)) - ∑ a ∈ Seg1, ((P_seg a).card : ℤ) := by
            simp_rw [hA, Finset.sum_sub_distrib, ← Finset.mul_sum]
          push_cast; rw [h1', h2']
          have hSA : (∑ a ∈ SegGe2, (segLen a : ℤ)) + ∑ a ∈ Seg1, (segLen a : ℤ) = (ℓ : ℤ) := by exact_mod_cast hSumAll
          have hPA : (∑ a ∈ SegGe2, ((P_seg a).card : ℤ)) + ∑ a ∈ Seg1, ((P_seg a).card : ℤ) = (B_mid.card : ℤ) := by exact_mod_cast hPinAll
          linarith
        omega
      have hEqZ : (((∑ a ∈ SegGe2, (2 * segLen a - 2 - (P_seg a).card)) +
          (∑ a ∈ Seg1, (1 - (P_seg a).card)) : ℕ) : ℤ) =
          ((2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card : ℕ) : ℤ) := by
        push_cast
        have h1' : (∑ a ∈ SegGe2, ((2 * segLen a - 2 - (P_seg a).card : ℕ) : ℤ)) =
            2 * (∑ a ∈ SegGe2, (segLen a : ℤ)) - 2 * (SegGe2.card : ℤ) - ∑ a ∈ SegGe2, ((P_seg a).card : ℤ) := by
          rw [Finset.sum_congr rfl hZ]
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        have h2' : (∑ a ∈ Seg1, ((1 - (P_seg a).card : ℕ) : ℤ)) =
            2 * (∑ a ∈ Seg1, (segLen a : ℤ)) - (Seg1.card : ℤ) - ∑ a ∈ Seg1, ((P_seg a).card : ℤ) := by
          rw [Finset.sum_congr rfl hZ1]
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        rw [h1', h2']
        have hSA : (∑ a ∈ SegGe2, (segLen a : ℤ)) + ∑ a ∈ Seg1, (segLen a : ℤ) = (ℓ : ℤ) := by exact_mod_cast hSumAll
        have hPA : (∑ a ∈ SegGe2, ((P_seg a).card : ℤ)) + ∑ a ∈ Seg1, ((P_seg a).card : ℤ) = (B_mid.card : ℤ) := by exact_mod_cast hPinAll
        have hSubZ : ((2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card : ℕ) : ℤ) =
            2 * (ℓ : ℤ) - 2 * (SegGe2.card : ℤ) - (Seg1.card : ℤ) - (B_mid.card : ℤ) := by omega
        linarith
      exact_mod_cast hEqZ
    have hProdN : (∏ a ∈ SegGe2, (n : ℝ) ^ (2 * segLen a - 2 - (P_seg a).card)) *
        (∏ a ∈ Seg1, (n : ℝ) ^ (1 - (P_seg a).card)) =
        (n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, hExpN]
    have hPow24 : (24 : ℝ) ^ (∑ a ∈ SegGe2, 2 * segLen a) * (24 : ℝ) ^ (∑ a ∈ Seg1, 2 * segLen a) =
        (24 : ℝ) ^ (2 * ℓ) := by
      rw [← pow_add, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hSumAll]
    have hLogLe : (Real.log (n : ℝ)) ^ (∑ a ∈ SegGe2, segLen a) ≤ (Real.log (n : ℝ)) ^ ℓ :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hMul := mul_le_mul hP2 hP1 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    calc (F_B.card : ℝ) ≤ _ := le_trans hProdCast hMul
      _ = ((24 : ℝ) ^ (∑ a ∈ SegGe2, 2 * segLen a) * (24 : ℝ) ^ (∑ a ∈ Seg1, 2 * segLen a)) *
            (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card * (Real.log (n : ℝ)) ^ (∑ a ∈ SegGe2, segLen a) *
            ((∏ a ∈ SegGe2, (n : ℝ) ^ (2 * segLen a - 2 - (P_seg a).card)) *
             (∏ a ∈ Seg1, (n : ℝ) ^ (1 - (P_seg a).card))) := by ring
      _ = (24 : ℝ) ^ (2 * ℓ) * (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card *
            (Real.log (n : ℝ)) ^ (∑ a ∈ SegGe2, segLen a) *
            (n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card) := by rw [hPow24, hProdN]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by positivity)) (by positivity)
  -- Relate `∏_{i ∉ B} wBase i` to `∏_i wBase i` via `B = B_mid ∪ B_junc`!
  have hBDisj : Disjoint B_mid B_junc := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
  have hBUnion : B_mid ∪ B_junc = B := by
    ext i; simp only [B_mid, B_junc, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h0 : i.1 % 2 = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, by omega⟩
  have hProdCompl : (∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) ≤
      (n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1) *
        ∏ i : Fin (2 * ℓ - 1), wBase i := by
    have hSplit : (∏ i : Fin (2 * ℓ - 1), wBase i) =
        (∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) * (∏ i ∈ B, wBase i) := by
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ B)]
    have hBGe : ((1 / (n : ℝ)) ^ B_mid.card) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (t - 1) ≤
        ∏ i ∈ B, wBase i := by
      rw [← hBUnion, Finset.prod_union hBDisj]
      have hM : (1 / (n : ℝ)) ^ B_mid.card ≤ ∏ i ∈ B_mid, wBase i := by
        calc _ = ∏ _i ∈ B_mid, (1 / (n : ℝ)) := by rw [Finset.prod_const]
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hwBaseGeInvN i)
      have hJ : ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (t - 1) ≤ ∏ i ∈ B_junc, wBase i := by
        calc _ = ∏ _i ∈ B_junc, (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by rw [Finset.prod_const, hBCardJunc]
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => by
                have hMod : i.1 % 2 = 1 := (Finset.mem_filter.mp hi).2
                have hF : bridgeIsPl midPlaced i = false := by unfold bridgeIsPl; rw [dif_neg (by omega)]
                dsimp only [wBase]; rw [if_neg (by simp [hF])]; exact hQSlLo i hF)
      exact mul_le_mul hM hJ (by positivity) (Finset.prod_nonneg fun i _ => (hwBasePos i).le)
    have hInvProd : ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) *
        (((1 / (n : ℝ)) ^ B_mid.card) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (t - 1)) = 1 := by
      have h1 : (n : ℝ) ^ B_mid.card * (1 / (n : ℝ)) ^ B_mid.card = 1 := by
        rw [← mul_pow, mul_one_div_cancel hnPos.ne', one_pow]
      have h2 : ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1) *
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (t - 1) = 1 := by
        rw [← mul_pow, ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, one_pow]
      calc _ = ((n : ℝ) ^ B_mid.card * (1 / (n : ℝ)) ^ B_mid.card) *
            (((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1) *
             ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (t - 1)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have hGe1 : 1 ≤ ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) *
        ∏ i ∈ B, wBase i :=
      calc (1 : ℝ)
          = ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) *
              (((1 / (n : ℝ)) ^ B_mid.card) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ (t - 1)) :=
            hInvProd.symm
        _ ≤ ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) *
              ∏ i ∈ B, wBase i :=
            mul_le_mul_of_nonneg_left hBGe (by positivity)
    rw [hSplit]
    calc ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i
        = (∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) * 1 := (mul_one _).symm
      _ ≤ (∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) *
            (((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) *
              ∏ i ∈ B, wBase i) :=
          mul_le_mul_of_nonneg_left hGe1 (Finset.prod_nonneg fun i _ => (hwBasePos i).le)
      _ = _ := by ring
  -- Exponent check via `DyadicPreExt.cor_unpinned_path_bridge_exponent`!
  have hCor := cor_unpinned_path_bridge_exponent hEpsPos SegGe2.card Seg1.card (by omega)
  have hExpLeZero : (2 : ℝ) - 2 * (SegGe2.card : ℝ) - (Seg1.card : ℝ) +
      ((t : ℝ) - 1) * (1 - (96 / 100 : ℝ) * certEps0) ≤ 0 := by
    have hId := hCor.2.1
    rw [hTAdd] at hId
    rw [hId]
    by_cases hG1 : 1 ≤ SegGe2.card
    · have hC1 := hCor.2.2.1 hG1; rwa [hTAdd] at hC1
    · have h0 : SegGe2.card = 0 := by omega
      have hTBig : Nat.ceil (4 / certEps0) + 2 ≤ t := by
        have hEqL : certScheduleBaseActual.Lblk = Nat.ceil (4 / certEps0) + 2 := by
          unfold ScheduleBase.Lblk; rw [certScheduleBaseActual_eps0]
        have hSum1 : Seg1.card = ℓ := by
          have hAll1 : ∀ a : Fin t, segLen a = 1 := fun a => by
            have hNot2 : a ∉ SegGe2 := fun h => by have := Finset.card_pos.mpr ⟨a, h⟩; omega
            have hIn1 : a ∈ Seg1 := by
              have hMem : a ∈ SegGe2 ∪ Seg1 := hSegUnion ▸ Finset.mem_univ a
              exact (Finset.mem_union.mp hMem).resolve_left hNot2
            exact (Finset.mem_filter.mp hIn1).2
          have hS : ∑ a : Fin t, segLen a = t := by simp [hAll1]
          omega
        omega
      have hNeg := hCor.2.2.2 h0 (by omega)
      rw [hTAdd] at hNeg
      linarith
  have hPowBridge :
      ((n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card)) *
        ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) ≤
      (n : ℝ) ^ (2 * ℓ) / (n : ℝ) ^ 2 := by
    have hSub : 2 * SegGe2.card + Seg1.card + B_mid.card ≤ 2 * ℓ := by
      have h1 : B_mid.card ≤ ℓ := by
        have hSubM : B_mid ⊆ (Finset.univ : Finset (Fin ℓ)).image (fun j : Fin ℓ => ⟨2 * j.1, by omega⟩) := by
          intro i hi; have hEv := (Finset.mem_filter.mp hi).2
          exact Finset.mem_image.mpr ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        exact le_trans (Finset.card_le_card hSubM) (le_trans Finset.card_image_le (by simp))
      have h2 : 2 * SegGe2.card + Seg1.card ≤ ℓ := by
        have hA : 2 * SegGe2.card ≤ ∑ a ∈ SegGe2, segLen a := by
          calc 2 * SegGe2.card = ∑ _a ∈ SegGe2, 2 := by simp [mul_comm]
            _ ≤ ∑ a ∈ SegGe2, segLen a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
        have hB' : Seg1.card ≤ ∑ a ∈ Seg1, segLen a := by
          calc Seg1.card = ∑ _a ∈ Seg1, 1 := by simp
            _ ≤ ∑ a ∈ Seg1, segLen a := Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.mp ha).2; omega
        have hS : ∑ a ∈ SegGe2, segLen a + ∑ a ∈ Seg1, segLen a = ℓ := by
          rw [← Finset.sum_union hSegDisj, hSegUnion, hSumSeg]
        omega
      omega
    have hLHS :
        ((n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card)) *
          ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1)) =
        ((n : ℝ) ^ (2 * ℓ) / (n : ℝ) ^ 2) *
          (n : ℝ) ^ ((2 : ℝ) - 2 * (SegGe2.card : ℝ) - (Seg1.card : ℝ) +
            ((t : ℝ) - 1) * (1 - (96 / 100 : ℝ) * certEps0)) := by
      have hCast1 : ((2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card : ℕ) : ℝ) =
          2 * (ℓ : ℝ) - 2 * (SegGe2.card : ℝ) - (Seg1.card : ℝ) - (B_mid.card : ℝ) := by
        have hZ : ((2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card : ℕ) : ℤ) =
            2 * (ℓ : ℤ) - 2 * (SegGe2.card : ℤ) - (Seg1.card : ℤ) - (B_mid.card : ℤ) := by omega
        exact_mod_cast hZ
      have hCastT : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub htGe1, Nat.cast_one]
      rw [← Real.rpow_natCast (n : ℝ) (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card),
          ← Real.rpow_natCast (n : ℝ) B_mid.card,
          ← Real.rpow_natCast ((n : ℝ) ^ _) (t - 1), ← Real.rpow_mul hnPos.le,
          ← Real.rpow_natCast (n : ℝ) (2 * ℓ), ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_sub hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      congr 1; rw [hCast1, hCastT]; push_cast; ring
    rw [hLHS]
    have hLe1 : (n : ℝ) ^ ((2 : ℝ) - 2 * (SegGe2.card : ℝ) - (Seg1.card : ℝ) +
        ((t : ℝ) - 1) * (1 - (96 / 100 : ℝ) * certEps0)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hExpLeZero).trans_eq (Real.rpow_zero (n : ℝ))
    exact mul_le_of_le_one_right (by positivity) hLe1
  -- Finally bound the prefactor `(24 : ℝ)^(2ℓ) * C_wt^(2ℓ - 1) * tauMax^{SegGe2.card} ≤ n^{0.004 * certEps0}`!
  have hPrefactor :
      (24 : ℝ) ^ (2 * ℓ) * C_wt ^ (2 * ℓ - 1) * (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card ≤
        (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by
    have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
      have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
      exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
    have hSeg2Le : SegGe2.card ≤ certScheduleBaseActual.Mstk := by
      have h1 : 2 * SegGe2.card ≤ ℓ := by
        calc 2 * SegGe2.card = ∑ _a ∈ SegGe2, 2 := by simp [mul_comm]
          _ ≤ ∑ a ∈ SegGe2, segLen a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
          _ ≤ ∑ a : Fin t, segLen a := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = ℓ := hSumSeg
      omega
    have hTauBd : (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
      le_trans (pow_le_pow_right₀ hTauGe1 hSeg2Le) hTauSmall
    have hCwtPow : C_wt ^ (2 * ℓ - 1) ≤ C0_wt ^ (2 * ℓ) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by
      dsimp only [C_wt]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (2 * ℓ - 1), ← Real.rpow_mul hnPos.le]
      have hC0Pow : C0_wt ^ (2 * ℓ - 1) ≤ C0_wt ^ (2 * ℓ) := pow_le_pow_right₀ (by linarith) (by omega)
      have hExp : concretePreExtB2Exp * ((2 * ℓ - 1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * certEps0 := by
        have hLe : ((2 * ℓ - 1 : ℕ) : ℝ) ≤ 2 * (certScheduleBaseActual.Mstk : ℝ) := by exact_mod_cast (by omega : 2 * ℓ - 1 ≤ 2 * certScheduleBaseActual.Mstk)
        calc concretePreExtB2Exp * ((2 * ℓ - 1 : ℕ) : ℝ)
            ≤ concretePreExtB2Exp * (2 * (certScheduleBaseActual.Mstk : ℝ)) :=
              mul_le_mul_of_nonneg_left hLe concretePreExtB2Exp_nonneg
          _ = (2 * (certScheduleBaseActual.Mstk : ℝ)) * concretePreExtB2Exp := by ring
          _ ≤ (1 / 1000 : ℝ) * certEps0 := two_Mstk_mul_concretePreExtB2Exp_le
      exact mul_le_mul hC0Pow (Real.rpow_le_rpow_of_exponent_le hn1 hExp) (by positivity) (by positivity)
    have hConstBd : (24 : ℝ) ^ (2 * ℓ) * C0_wt ^ (2 * ℓ) ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by
      rw [← mul_pow]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega : 2 * ℓ ≤ 2 * certScheduleBaseActual.Mstk)) hConstSmall
    have hProd3 : (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) *
        (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc (24 : ℝ) ^ (2 * ℓ) * C_wt ^ (2 * ℓ - 1) * (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card
        ≤ (24 : ℝ) ^ (2 * ℓ) * (C0_wt ^ (2 * ℓ) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
            (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCwtPow (by positivity)) hTauBd (by positivity) (by positivity)
      _ = ((24 : ℝ) ^ (2 * ℓ) * C0_wt ^ (2 * ℓ)) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) *
            (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by ring
      _ ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) *
            (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConstBd (by positivity)) (by positivity)
      _ ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := hProd3
  -- Combine `hSLeCard`, `hFBReal`, `hProdCompl`, `hPowBridge`, and `hPrefactor`!
  have hLogBridge : (((n : ℝ) ^ (2 * ℓ) / (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ ℓ) * (∏ i : Fin (2 * ℓ - 1), wBase i) =
      bridgeBaseScale hn M_dir RB2 k ℓ midPlaced cellOf := by
    unfold bridgeBaseScale
    rw [mul_pow, ← pow_mul]; ring
  calc preExtS (bridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf) wt B ψ
      ≤ (F_B.card : ℝ) * (C_wt ^ (2 * ℓ - 1) * ∏ i ∈ (Finset.univ : Finset (Fin (2 * ℓ - 1))) \ B, wBase i) := hSLeCard
    _ ≤ (((24 : ℝ) ^ (2 * ℓ) * (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card * (Real.log (n : ℝ)) ^ ℓ) *
          ((n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card))) *
          (C_wt ^ (2 * ℓ - 1) * ((n : ℝ) ^ B_mid.card *
            ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1) * ∏ i : Fin (2 * ℓ - 1), wBase i)) :=
        mul_le_mul hFBReal (mul_le_mul_of_nonneg_left hProdCompl (by positivity))
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (hwBasePos i).le)) (by positivity)
    _ = ((24 : ℝ) ^ (2 * ℓ) * C_wt ^ (2 * ℓ - 1) * (tauMax (4 * n ^ 2) : ℝ) ^ SegGe2.card) *
          (((n : ℝ) ^ (2 * ℓ - 2 * SegGe2.card - Seg1.card - B_mid.card)) *
           ((n : ℝ) ^ B_mid.card * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) ^ (t - 1))) *
          ((Real.log (n : ℝ)) ^ ℓ * ∏ i : Fin (2 * ℓ - 1), wBase i) := by ring
    _ ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * ((n : ℝ) ^ (2 * ℓ) / (n : ℝ) ^ 2) *
          ((Real.log (n : ℝ)) ^ ℓ * ∏ i : Fin (2 * ℓ - 1), wBase i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hPrefactor hPowBridge (by positivity) (by positivity))
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (hwBasePos i).le))
    _ = (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * bridgeBaseScale hn M_dir RB2 k ℓ midPlaced cellOf := by
        rw [← hLogBridge]; ring

/-! ### 3. Local Forest Patterns (`m = 2` Cone-Closing & `m = 3` 4-Cycle / Pendant Bridge) -/

/-- `m = 2` cone-closing family `(w₀, w₁)` from off-line root `a ∉ L = primLinePts p₁ p₂`:
    `w₀ ∈ L ∩ cellPts c₀`, `w₁ ∈ cellPts c₁`, `Collinear a w₀ w₁`, `RB2 < r_∞(a, w₀)`. -/
noncomputable def coneClosingFamily {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (a p₁ p₂ : Fin n × Fin n) (c₀ c₁ : PaperRefinedCell R0) :
    Finset (Fin 2 → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    f 0 ≠ a ∧ f 1 ≠ a ∧
    f 0 ∈ primLinePts p₁ p₂ ∧
    f 0 ∈ paperRefinedCellPts hn R0 M_dir c₀ ∧
    f 1 ∈ paperRefinedCellPts hn R0 M_dir c₁ ∧
    Collinear (Process.toZ a) (Process.toZ (f 0)) (Process.toZ (f 1)) ∧
    RB2 < rInfVec (primVec (((f 0).1 : ℤ) - (a.1 : ℤ), ((f 0).2 : ℤ) - (a.2 : ℤ)))

/-- Base scale for `coneClosingFamily`:
    `1 + (n / min(RB2, r_∞(L))) * w₀ * w₁ + (n / RB2) * w₁`. -/
noncomputable def coneBaseScale {n : ℕ} (hn : 0 < n) (M_dir RB2 k : ℕ)
    (p₁ p₂ : Fin n × Fin n) (isPl : Fin 2 → Bool)
    (c₀ c₁ : PaperRefinedCell certScheduleBaseActual.R0) : ℝ :=
  let w₀ : ℝ := if isPl 0 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₀
  let w₁ : ℝ := if isPl 1 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₁
  let rL : ℕ := max 1 (rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))))
  1 + ((n : ℝ) / ((min RB2 rL : ℕ) : ℝ)) * w₀ * w₁ + ((n : ℝ) / (RB2 : ℝ)) * w₁

theorem coneClosingFamily_preExtPsi_le
    {n M_dir RB2 k : ℕ} (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2)
    {c_cell : ℝ} (hcCell : 0 < c_cell)
    (hSmall : 30 * (max (8 / c_cell) 3) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0))
    {a p₁ p₂ : Fin n × Fin n} (hp : p₁ ≠ p₂)
    (hNotCol : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a))
    (isPl : Fin 2 → Bool) (c₀ c₁ : PaperRefinedCell certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let wt := concretePreExtSiteWt hn M_dir RB2 k c_cell isPl
    preExtPsi (coneClosingFamily hn certScheduleBaseActual.R0 M_dir RB2 a p₁ p₂ c₀ c₁) wt ≤
      ((n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁ := by
  intro hn wt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
    exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
  let w₀ : ℝ := if isPl 0 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₀
  let w₁ : ℝ := if isPl 1 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₁
  have hw₀0 : 0 ≤ w₀ := by dsimp only [w₀]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hw₁0 : 0 ≤ w₁ := by dsimp only [w₁]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hw₀Le1 : w₀ ≤ 1 := by
    dsimp only [w₀]; split_ifs
    · rw [div_le_one hnPos]; exact hn1
    · unfold concreteQSlCell concreteQSlHatGen
      apply Real.exp_le_one_iff.mpr
      have := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0_pos.le (show (0 : ℝ) ≤ certScheduleBaseActual.uMax by rw [certScheduleBaseActual_uMax]; norm_num)
        certScheduleBaseActual.eta1_pos.le k c₀
      have hLog0 : 0 ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
      nlinarith
  let C0_wt : ℝ := max (8 / c_cell) 3
  let C_wt : ℝ := C0_wt * ((n : ℝ) ^ concretePreExtB2Exp)
  have hC0Ge3 : 3 ≤ C0_wt := le_max_right _ _
  have hB2Le : ((n : ℝ) ^ concretePreExtB2Exp) ^ 2 ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]
    have hEps0 : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [concretePreExtB2Exp_le_sharp, hEps0])
  have hWt0 : ∀ z ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₀, wt 0 z ≤ C_wt * w₀ := fun z hz => by
    dsimp only [wt, w₀, C_wt, C0_wt]; unfold concretePreExtSiteWt
    split_ifs
    · have h1 : 8 / c_cell ≤ max (8 / c_cell) 3 := le_max_left _ _
      have hEq : ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ) =
          (8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp) * (1 / (n : ℝ)) := by ring
      rw [hEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    · rw [(Finset.mem_filter.mp hz).2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
  have hWt1 : ∀ z ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁, wt 1 z ≤ C_wt * w₁ := fun z hz => by
    dsimp only [wt, w₁, C_wt, C0_wt]; unfold concretePreExtSiteWt
    split_ifs
    · have h1 : 8 / c_cell ≤ max (8 / c_cell) 3 := le_max_left _ _
      have hEq : ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ) =
          (8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp) * (1 / (n : ℝ)) := by ring
      rw [hEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    · rw [(Finset.mem_filter.mp hz).2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
  have hBaseGe1 : 1 ≤ coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁ := by
    unfold coneBaseScale; dsimp only
    have : 0 ≤ (n : ℝ) / ((min RB2 (max 1 (rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))))) : ℕ) : ℝ) * w₀ * w₁ := by positivity
    have : 0 ≤ (n : ℝ) / (RB2 : ℝ) * w₁ := by positivity
    linarith
  have hPref : 30 * C_wt ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by
    dsimp only [C_wt]; rw [mul_pow]
    calc 30 * (C0_wt ^ 2 * ((n : ℝ) ^ concretePreExtB2Exp) ^ 2) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)
        = (30 * C0_wt ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ concretePreExtB2Exp) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
          mul_le_mul hSmall hB2Le (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hPrefGeCwt : C_wt ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by
    have hCwtGe1 : 1 ≤ C_wt := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ concretePreExtB2Exp := Real.one_le_rpow hn1 concretePreExtB2Exp_nonneg
      dsimp only [C_wt]; nlinarith
    have : C_wt ≤ 30 * C_wt ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
      have hSq : C_wt ≤ C_wt ^ 2 := by nlinarith only [hCwtGe1]
      have hTL : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by nlinarith only [hTauGe1, hLogGe2]
      nlinarith only [hSq, hTL, hCwtGe1]
    linarith
  rw [preExtPsi_le_iff (by decide : 0 < 2) _ _
    (le_trans hBaseGe1 (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow hn1 (by unfold certEps0; positivity))))]
  intro B hB ψ
  set F_B := (coneClosingFamily hn certScheduleBaseActual.R0 M_dir RB2 a p₁ p₂ c₀ c₁).filter
    fun f => ∀ i : {i : Fin 2 // i ∈ B}, f i.1 = ψ i
  have hDiffNe : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply hp; exact Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega))
      (Fin.ext (by have := congrArg Prod.snd h0; omega))
  have hPrimE := isPrimitiveVec_primVec hDiffNe
  have hrInfPos : 1 ≤ rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) := by
    unfold rInfVec; by_contra h0; push Not at h0
    have h1 : (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))).1.natAbs = 0 := by omega
    have h2 : (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))).2.natAbs = 0 := by omega
    unfold IsPrimitiveVec at hPrimE; rw [h1, h2] at hPrimE; simp at hPrimE
  by_cases h0 : (0 : Fin 2) ∈ B <;> by_cases h1 : (1 : Fin 2) ∈ B
  · exfalso; apply hB; ext i; fin_cases i <;> simp [h0, h1]
  · -- `B = {0}`: `f 0 = x₀` fixed (`RB2 < r_∞(a, x₀)`), `f 1 ∈ primLinePts a x₀` (`≤ 3 * n / RB2` choices)!
    have hSD : (Finset.univ : Finset (Fin 2)) \ B = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _
    rw [hSD]
    by_cases hEmp : F_B = ∅
    · rw [hEmp, Finset.sum_empty]; positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      set x₀ := ψ ⟨0, h0⟩
      have hf0x : f₀ 0 = x₀ := (Finset.mem_filter.mp hf₀).2 ⟨0, h0⟩
      have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
      have hNeA : a ≠ x₀ := (hf0x ▸ hG0.2.1).symm
      have hHS0 : RB2 < rInfVec (primVec ((x₀.1 : ℤ) - (a.1 : ℤ), (x₀.2 : ℤ) - (a.2 : ℤ))) :=
        hf0x ▸ hG0.2.2.2.2.2.2.2
      have hInj : Set.InjOn (fun f : Fin 2 → Fin n × Fin n => f 1) (F_B : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨0, h0⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨0, h0⟩).symm
        · exact hEq
      have hSub : F_B.image (fun f => f 1) ⊆ primLinePts a x₀ := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfx : f 0 = x₀ := (Finset.mem_filter.mp hf).2 ⟨0, h0⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx ▸ hGf.2.2.2.2.2.2.1⟩
      have hCard : (F_B.card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
        have hC : F_B.card ≤ (primLinePts a x₀).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
        exact le_trans (by exact_mod_cast hC) (card_primLinePts_le_of_rInf_gt hRB2 hNeA hHS0)
      have hSum : ∑ f ∈ F_B, ∏ i ∈ ({1} : Finset (Fin 2)), wt i (f i) ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (C_wt * w₁) := by
        calc ∑ f ∈ F_B, ∏ i ∈ ({1} : Finset (Fin 2)), wt i (f i)
            ≤ ∑ _f ∈ F_B, (C_wt * w₁) := Finset.sum_le_sum fun f hf => by
                rw [Finset.prod_singleton]
                exact hWt1 (f 1) (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.2.2.2.1
          _ = (F_B.card : ℝ) * (C_wt * w₁) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
      have hW1Le1 : w₁ ≤ 1 := by
        dsimp only [w₁]; split_ifs
        · rw [div_le_one hnPos]; exact hn1
        · unfold concreteQSlCell concreteQSlHatGen; apply Real.exp_le_one_iff.mpr
          have := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
            certScheduleBaseActual.C0_pos.le (show (0 : ℝ) ≤ certScheduleBaseActual.uMax by rw [certScheduleBaseActual_uMax]; norm_num)
            certScheduleBaseActual.eta1_pos.le k c₁
          have hLog0 : 0 ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
          nlinarith
      have h3C : 2 * C_wt ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by
        have hCwtGe1 : 1 ≤ C_wt := by
          have : (1 : ℝ) ≤ (n : ℝ) ^ concretePreExtB2Exp := Real.one_le_rpow hn1 concretePreExtB2Exp_nonneg
          dsimp only [C_wt]; nlinarith
        have : 2 * C_wt ≤ 30 * C_wt ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
          have hSq : C_wt ≤ C_wt ^ 2 := by nlinarith only [hCwtGe1]
          have hTL : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by nlinarith only [hTauGe1, hLogGe2]
          nlinarith only [hSq, hTL, hCwtGe1]
        linarith
      have hBase : 1 + ((n : ℝ) / (RB2 : ℝ)) * w₁ ≤ coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁ := by
        unfold coneBaseScale; dsimp only
        have : 0 ≤ (n : ℝ) / ((min RB2 (max 1 (rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))))) : ℕ) : ℝ) * w₀ * w₁ := by positivity
        linarith
      calc _ ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (C_wt * w₁) := hSum
        _ = (2 * C_wt) * (((n : ℝ) / (RB2 : ℝ)) * w₁) + C_wt * w₁ := by ring
        _ ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * (((n : ℝ) / (RB2 : ℝ)) * w₁) +
              (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * 1 := by
            have hA := mul_le_mul_of_nonneg_right h3C (by positivity : 0 ≤ (n : ℝ) / (RB2 : ℝ) * w₁)
            have hB' := mul_le_mul hPrefGeCwt hW1Le1 hw₁0 (by positivity)
            linarith
        _ = (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * (1 + ((n : ℝ) / (RB2 : ℝ)) * w₁) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hBase (by positivity)
  · -- `B = {1}`: `f 1 = x₁` fixed (`x₁ ≠ a`), `f 0 ∈ primLinePts p₁ p₂ ∩ primLinePts a x₁` (`≤ 1` choice!)
    have hSD : (Finset.univ : Finset (Fin 2)) \ B = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _
    rw [hSD]
    by_cases hEmp : F_B = ∅
    · rw [hEmp, Finset.sum_empty]; positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      set x₁ := ψ ⟨1, h1⟩
      have hf0x : f₀ 1 = x₁ := (Finset.mem_filter.mp hf₀).2 ⟨1, h1⟩
      have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
      have hNeA : a ≠ x₁ := (hf0x ▸ hG0.2.2.1).symm
      have hInj : Set.InjOn (fun f : Fin 2 → Fin n × Fin n => f 0) (F_B : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
        · exact hEq
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨1, h1⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨1, h1⟩).symm
      have hSub : F_B.image (fun f => f 0) ⊆ primLinePts p₁ p₂ ∩ primLinePts a x₁ := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfx : f 1 = x₁ := (Finset.mem_filter.mp hf).2 ⟨1, h1⟩
        exact Finset.mem_inter.mpr ⟨hGf.2.2.2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.1).2.1⟩⟩
      have hCard : F_B.card ≤ 1 := by
        rw [← Finset.card_image_of_injOn hInj]
        exact le_trans (Finset.card_le_card hSub) (card_primLine_inter_ne_le_one hp hNeA (Or.inl hNotCol))
      calc ∑ f ∈ F_B, ∏ i ∈ ({0} : Finset (Fin 2)), wt i (f i)
          ≤ ∑ _f ∈ F_B, (C_wt * w₀) := Finset.sum_le_sum fun f hf => by
              rw [Finset.prod_singleton]
              exact hWt0 (f 0) (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.2.2.1
        _ = (F_B.card : ℝ) * (C_wt * w₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (C_wt * 1) := mul_le_mul (by exact_mod_cast hCard) (mul_le_mul_of_nonneg_left hw₀Le1 (by positivity)) (by positivity) zero_le_one
        _ ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁ := by
            rw [one_mul, mul_one]; exact le_trans hPrefGeCwt (le_mul_of_one_le_right (by positivity) hBaseGe1)
  · -- `B = ∅`: direct `card_cone_pairs_le`!
    have hSD : (Finset.univ : Finset (Fin 2)) \ B = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _
    rw [hSD]
    let S_cone := (primLinePts p₁ p₂).filter fun w₀ =>
      RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ)))
    have hCardLe : (F_B.card : ℝ) ≤ ∑ w₀ ∈ S_cone, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ) := by
      have hPart : F_B.card ≤ ∑ w₀ ∈ S_cone, (F_B.filter fun f => f 0 = w₀).card := by
        have hSub : F_B ⊆ S_cone.biUnion (fun w₀ => F_B.filter fun f => f 0 = w₀) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          exact Finset.mem_biUnion.mpr ⟨f 0, Finset.mem_filter.mpr ⟨hGf.2.2.2.1, hGf.2.2.2.2.2.2.2⟩,
            Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFib : ∀ w₀ ∈ S_cone, (F_B.filter fun f => f 0 = w₀).card ≤
          ((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card := fun w₀ _ => by
        have hInj : Set.InjOn (fun f : Fin 2 → Fin n × Fin n => f 1) ((F_B.filter fun f => f 0 = w₀) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
          · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
          · exact hEq
        have hImg : (F_B.filter fun f => f 0 = w₀).image (fun f => f 1) ⊆
            (primLinePts a w₀).filter fun w₁ => w₁ ≠ a := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2
          have hf0 := (Finset.mem_filter.mp hf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hGf.2.2.2.2.2.2.1⟩,
            hGf.2.2.1⟩
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
      exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
    have hCone := card_cone_pairs_le (by omega : 1 ≤ n) hRB2 hp hNotCol
    set rL := max 1 (rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))))
    have hrLEq : rL = rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) := max_eq_right hrInfPos
    have hMinPos : (0 : ℝ) < ((min RB2 rL : ℕ) : ℝ) := by exact_mod_cast lt_min hRB2 (by dsimp [rL]; omega)
    have hBr : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
        rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) ≤
        10 * Real.log (n : ℝ) / ((min RB2 rL : ℕ) : ℝ) := by
      have h1 : 1 / (RB2 : ℝ) ≤ 1 / ((min RB2 rL : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hMinPos (by exact_mod_cast Nat.min_le_left RB2 rL)
      have hEGe : ((min RB2 rL : ℕ) : ℝ) ≤ rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) :=
        le_trans (by exact_mod_cast le_trans (Nat.min_le_right RB2 rL) (le_of_eq hrLEq)) (rInfVec_le_rEuclid _)
      have h2 : (4 * Real.log (n : ℝ) + 6) / rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) ≤
          (4 * Real.log (n : ℝ) + 6) / ((min RB2 rL : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hMinPos hEGe
      have h3 : 1 / ((min RB2 rL : ℕ) : ℝ) + (4 * Real.log (n : ℝ) + 6) / ((min RB2 rL : ℕ) : ℝ) =
          (4 * Real.log (n : ℝ) + 7) / ((min RB2 rL : ℕ) : ℝ) := by ring
      have h4 : (4 * Real.log (n : ℝ) + 7) / ((min RB2 rL : ℕ) : ℝ) ≤ 10 * Real.log (n : ℝ) / ((min RB2 rL : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hMinPos.le
      linarith
    have hSumF : ∑ f ∈ F_B, ∏ i : Fin 2, wt i (f i) ≤ (F_B.card : ℝ) * (C_wt ^ 2 * w₀ * w₁) := by
      calc ∑ f ∈ F_B, ∏ i : Fin 2, wt i (f i)
          ≤ ∑ _f ∈ F_B, (C_wt ^ 2 * w₀ * w₁) := Finset.sum_le_sum fun f hf => by
              have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
              rw [Fin.prod_univ_two]
              have hA := hWt0 (f 0) hGf.2.2.2.2.1
              have hB' := hWt1 (f 1) hGf.2.2.2.2.2.1
              have hM := mul_le_mul hA hB' (concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell isPl 1 (f 1)) (by positivity)
              linarith
        _ = (F_B.card : ℝ) * (C_wt ^ 2 * w₀ * w₁) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBase : ((n : ℝ) / ((min RB2 rL : ℕ) : ℝ)) * w₀ * w₁ ≤ coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁ := by
      unfold coneBaseScale; dsimp only
      have : (0 : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) * w₁ := by positivity
      linarith
    calc ∑ f ∈ F_B, ∏ i : Fin 2, wt i (f i)
        ≤ (F_B.card : ℝ) * (C_wt ^ 2 * w₀ * w₁) := hSumF
      _ ≤ (3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (10 * Real.log (n : ℝ) / ((min RB2 rL : ℕ) : ℝ))) *
            (C_wt ^ 2 * w₀ * w₁) :=
          mul_le_mul_of_nonneg_right (le_trans (le_trans hCardLe hCone)
            (mul_le_mul_of_nonneg_left hBr (by positivity))) (by positivity)
      _ = (30 * C_wt ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) *
            (((n : ℝ) / ((min RB2 rL : ℕ) : ℝ)) * w₀ * w₁) := by ring
      _ ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) * coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁ :=
          mul_le_mul hPref hBase (by positivity) (by positivity)

/-- `m = 3` 4-cycle / closed-pendant bridge family `(u₁, z₁, u₂)` between distinct `a ≠ b`:
    `z₁ ∉ L(a, b)`, `Collinear a u₁ z₁`, `Collinear b u₂ z₁`, `RB2 < r_∞(a, z₁)`, `RB2 < r_∞(b, z₁)`. -/
noncomputable def fourCycleBridgeFamily {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (a b : Fin n × Fin n) (c₀ c₁ c₂ : PaperRefinedCell R0) :
    Finset (Fin 3 → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    f 0 ≠ a ∧ f 1 ≠ a ∧ f 1 ≠ b ∧ f 2 ≠ b ∧
    f 0 ∈ paperRefinedCellPts hn R0 M_dir c₀ ∧
    f 1 ∈ paperRefinedCellPts hn R0 M_dir c₁ ∧
    f 2 ∈ paperRefinedCellPts hn R0 M_dir c₂ ∧
    ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ (f 1)) ∧
    Collinear (Process.toZ a) (Process.toZ (f 0)) (Process.toZ (f 1)) ∧
    Collinear (Process.toZ b) (Process.toZ (f 2)) (Process.toZ (f 1)) ∧
    RB2 < rInfVec (primVec (((f 1).1 : ℤ) - (a.1 : ℤ), ((f 1).2 : ℤ) - (a.2 : ℤ))) ∧
    RB2 < rInfVec (primVec (((f 1).1 : ℤ) - (b.1 : ℤ), ((f 1).2 : ℤ) - (b.2 : ℤ)))

def fourCycleIsPl (midPlaced : Fin 2 → Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => midPlaced 0
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => midPlaced 1

/-- Base scale for `fourCycleBridgeFamily`: covers ALL 7 proper subsets `B ⊊ Fin 3`! -/
noncomputable def fourCycleBaseScale {n : ℕ} (hn : 0 < n) (M_dir RB2 k : ℕ)
    (midPlaced : Fin 2 → Bool) (c₀ c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0) : ℝ :=
  let w₀ : ℝ := if midPlaced 0 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₀
  let q₁ : ℝ := concreteQSlCell hn M_dir RB2 k c₁
  let w₂ : ℝ := if midPlaced 1 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₂
  1 + ((n : ℝ) ^ 2) * w₀ * q₁ * w₂ +
    ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (w₀ + w₂) +
    (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂

set_option maxHeartbeats 1200000 in
theorem fourCycleBridgeFamily_preExtPsi_le
    {n M_dir RB2 k : ℕ} (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2)
    {c_cell : ℝ} (hcCell : 0 < c_cell)
    (hSmall : 16000 * (max (8 / c_cell) 3) ^ 3 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0))
    {a b : Fin n × Fin n} (hab : a ≠ b)
    (midPlaced : Fin 2 → Bool) (c₀ c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let wt := concretePreExtSiteWt hn M_dir RB2 k c_cell (fourCycleIsPl midPlaced)
    preExtPsi (fourCycleBridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 a b c₀ c₁ c₂) wt ≤
      ((n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
  intro hn wt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
    exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
  let w₀ : ℝ := if midPlaced 0 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₀
  let q₁ : ℝ := concreteQSlCell hn M_dir RB2 k c₁
  let w₂ : ℝ := if midPlaced 1 then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k c₂
  have hw₀0 : 0 ≤ w₀ := by dsimp only [w₀]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hq₁0 : 0 ≤ q₁ := (Real.exp_pos _).le
  have hw₂0 : 0 ≤ w₂ := by dsimp only [w₂]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hQLe1 : ∀ c, concreteQSlCell hn M_dir RB2 k c ≤ 1 := fun c => by
    unfold concreteQSlCell concreteQSlHatGen; apply Real.exp_le_one_iff.mpr
    have := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0_pos.le (show (0 : ℝ) ≤ certScheduleBaseActual.uMax by rw [certScheduleBaseActual_uMax]; norm_num)
      certScheduleBaseActual.eta1_pos.le k c
    have hLog0 : 0 ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    nlinarith
  have hw₀1 : w₀ ≤ 1 := by dsimp only [w₀]; split_ifs; exact (div_le_one hnPos).mpr hn1; exact hQLe1 c₀
  have hq₁1 : q₁ ≤ 1 := hQLe1 c₁
  have hw₂1 : w₂ ≤ 1 := by dsimp only [w₂]; split_ifs; exact (div_le_one hnPos).mpr hn1; exact hQLe1 c₂
  let C0_wt : ℝ := max (8 / c_cell) 3
  let C_wt : ℝ := C0_wt * ((n : ℝ) ^ concretePreExtB2Exp)
  have hC0Ge3 : 3 ≤ C0_wt := le_max_right _ _
  have hCwtGe1 : 1 ≤ C_wt := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ concretePreExtB2Exp := Real.one_le_rpow hn1 concretePreExtB2Exp_nonneg
    dsimp only [C_wt]; nlinarith
  have hCwtSqLe : C_wt ≤ C_wt ^ 2 := by nlinarith only [hCwtGe1]
  have hCwtCuLe : C_wt ^ 2 ≤ C_wt ^ 3 := by
    have hEq : C_wt ^ 3 = C_wt * C_wt ^ 2 := by ring
    nlinarith only [hCwtGe1, hEq, sq_nonneg C_wt]
  have hCwt1Cu : C_wt ≤ C_wt ^ 3 := le_trans hCwtSqLe hCwtCuLe
  have hB2Le : ((n : ℝ) ^ concretePreExtB2Exp) ^ 3 ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) 3, ← Real.rpow_mul hnPos.le]
    have hEps0 : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [concretePreExtB2Exp_le_sharp, hEps0])
  have hPref : 16000 * C_wt ^ 3 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by
    dsimp only [C_wt]; rw [mul_pow]
    calc 16000 * (C0_wt ^ 3 * ((n : ℝ) ^ concretePreExtB2Exp) ^ 3) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2
        = (16000 * C0_wt ^ 3 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2) *
            ((n : ℝ) ^ concretePreExtB2Exp) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
          mul_le_mul hSmall hB2Le (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hPrefC3 : ∀ M : ℝ, 0 ≤ M → M ≤ 16000 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2 →
      M * C_wt ^ 3 ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) := fun M _ hM =>
    le_trans (by nlinarith [pow_nonneg (by linarith : 0 ≤ C_wt) 3]) hPref
  have hBaseGe1 : 1 ≤ fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
    unfold fourCycleBaseScale; dsimp only
    have : 0 ≤ ((n : ℝ) ^ 2) * w₀ * q₁ * w₂ := by positivity
    have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (w₀ + w₂) := by positivity
    have : 0 ≤ (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂ := by positivity
    linarith
  have hWt0 : ∀ z ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₀, wt 0 z ≤ C_wt * w₀ := fun z hz => by
    dsimp only [wt, w₀, C_wt, C0_wt]; unfold concretePreExtSiteWt fourCycleIsPl; dsimp only
    split_ifs
    · have hEq : ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ) =
          (8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp) * (1 / (n : ℝ)) := by ring
      rw [hEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    · rw [(Finset.mem_filter.mp hz).2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
  have hWt1 : ∀ z ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁, wt 1 z ≤ C_wt * q₁ := fun z hz => by
    dsimp only [wt, q₁, C_wt, C0_wt]; unfold concretePreExtSiteWt fourCycleIsPl; dsimp only
    rw [if_neg (by decide), (Finset.mem_filter.mp hz).2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
  have hWt2 : ∀ z ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₂, wt 2 z ≤ C_wt * w₂ := fun z hz => by
    dsimp only [wt, w₂, C_wt, C0_wt]; unfold concretePreExtSiteWt fourCycleIsPl; dsimp only
    split_ifs
    · have hEq : ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ) =
          (8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp) * (1 / (n : ℝ)) := by ring
      rw [hEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    · rw [(Finset.mem_filter.mp hz).2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
  rw [preExtPsi_le_iff (by decide : 0 < 3) _ _
    (le_trans hBaseGe1 (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow hn1 (by unfold certEps0; positivity))))]
  intro B hB ψ
  set F_B := (fourCycleBridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 a b c₀ c₁ c₂).filter
    fun f => ∀ i : {i : Fin 3 // i ∈ B}, f i.1 = ψ i
  by_cases hEmp : F_B = ∅
  · unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hEmp, Finset.sum_empty]; positivity
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
  -- Helper: bound `F_B` in each of the 7 proper subsets `B ⊊ Fin 3`:
  by_cases h0 : (0 : Fin 3) ∈ B <;> by_cases h1 : (1 : Fin 3) ∈ B <;> by_cases h2 : (2 : Fin 3) ∈ B
  · exfalso; apply hB; ext i; fin_cases i <;> simp [h0, h1, h2]
  · -- `B = {0, 1}`: `f 1 = z₁` fixed, `f 2 ∈ primLinePts b z₁` (`≤ 2 n / RB2 + 1`)!
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = {2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    set z₁ := ψ ⟨1, h1⟩
    have hf0z : f₀ 1 = z₁ := (Finset.mem_filter.mp hf₀).2 ⟨1, h1⟩
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hCard : (F_B.card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
      have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f 2) (F_B : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨0, h0⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨0, h0⟩).symm
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨1, h1⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨1, h1⟩).symm
        · exact hEq
      have hSub : F_B.image (fun f => f 2) ⊆ primLinePts b z₁ := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfz : f 1 = z₁ := (Finset.mem_filter.mp hf).2 ⟨1, h1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.2.1).2.1⟩
      have hC : F_B.card ≤ (primLinePts b z₁).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      exact le_trans (by exact_mod_cast hC)
        (card_primLinePts_le_of_rInf_gt hRB2 (hf0z ▸ hG0.2.2.2.1).symm (hf0z ▸ hG0.2.2.2.2.2.2.2.2.2.2.2.2))
    have hSum : ∑ f ∈ F_B, ∏ i ∈ ({2} : Finset (Fin 3)), wt i (f i) ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (C_wt * w₂) := by
      calc _ ≤ ∑ _f ∈ F_B, (C_wt * w₂) := Finset.sum_le_sum fun f hf => by
              rw [Finset.prod_singleton]; exact hWt2 (f 2) (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.2.2.2.2.2.1
        _ = (F_B.card : ℝ) * (C_wt * w₂) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
    have h4C : 2 * C_wt ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) :=
      le_trans (by nlinarith only [hCwt1Cu])
        (hPrefC3 2 (by norm_num) (by nlinarith only [hTauGe1, hLogGe2]))
    have hBase : 1 + ((n : ℝ) / (RB2 : ℝ)) * w₂ ≤ fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
      unfold fourCycleBaseScale; dsimp only
      have : 0 ≤ (n : ℝ) ^ 2 * w₀ * q₁ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 * w₀ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * (q₁ * w₀ + q₁ * w₂ + w₀) := by positivity
      nlinarith
    calc _ ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (C_wt * w₂) := hSum
      _ = (2 * C_wt) * (((n : ℝ) / (RB2 : ℝ)) * w₂) + C_wt * w₂ := by ring
      _ ≤ (2 * C_wt) * (((n : ℝ) / (RB2 : ℝ)) * w₂) + (2 * C_wt) * 1 := by nlinarith only [hw₂1, hCwtGe1]
      _ = (2 * C_wt) * (1 + ((n : ℝ) / (RB2 : ℝ)) * w₂) := by ring
      _ ≤ _ := mul_le_mul h4C hBase (by positivity) (by positivity)
  · -- `B = {0, 2}`: `f 1 ∈ primLinePts a (ψ 0) ∩ primLinePts b (ψ 2)` (`≤ 1` choice!)
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = {1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    set x₀ := ψ ⟨0, h0⟩; set x₂ := ψ ⟨2, h2⟩
    have hf00 : f₀ 0 = x₀ := (Finset.mem_filter.mp hf₀).2 ⟨0, h0⟩
    have hf02 : f₀ 2 = x₂ := (Finset.mem_filter.mp hf₀).2 ⟨2, h2⟩
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hNe0 : a ≠ x₀ := (hf00 ▸ hG0.2.1).symm
    have hNe2 : b ≠ x₂ := (hf02 ▸ hG0.2.2.2.2.1).symm
    have hNotColB : ¬ Collinear (Process.toZ a) (Process.toZ x₀) (Process.toZ b) := fun hColB => by
      apply hG0.2.2.2.2.2.2.2.2.1
      exact collinear_trans_of_ne (fun h => hNe0 (toZ_injective h)) hColB (hf00 ▸ hG0.2.2.2.2.2.2.2.2.2.1)
    have hCard : F_B.card ≤ 1 := by
      have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f 1) (F_B : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨0, h0⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨0, h0⟩).symm
        · exact hEq
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨2, h2⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨2, h2⟩).symm
      have hSub : F_B.image (fun f => f 1) ⊆ primLinePts a x₀ ∩ primLinePts b x₂ := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfx0 : f 0 = x₀ := (Finset.mem_filter.mp hf).2 ⟨0, h0⟩
        have hfx2 : f 2 = x₂ := (Finset.mem_filter.mp hf).2 ⟨2, h2⟩
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx0 ▸ hGf.2.2.2.2.2.2.2.2.2.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx2 ▸ hGf.2.2.2.2.2.2.2.2.2.2.1⟩⟩
      rw [← Finset.card_image_of_injOn hInj]
      exact le_trans (Finset.card_le_card hSub) (card_primLine_inter_ne_le_one hNe0 hNe2 (Or.inl hNotColB))
    have hCLe : C_wt ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) :=
      le_trans (by nlinarith only [hCwt1Cu]) (hPrefC3 1 zero_le_one (by nlinarith only [hTauGe1, hLogGe2]))
    calc _ ≤ ∑ _f ∈ F_B, (C_wt * q₁) := Finset.sum_le_sum fun f hf => by
            rw [Finset.prod_singleton]; exact hWt1 (f 1) (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.2.2.2.2.1
      _ = (F_B.card : ℝ) * (C_wt * q₁) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (C_wt * 1) := mul_le_mul (by exact_mod_cast hCard) (mul_le_mul_of_nonneg_left hq₁1 (by positivity)) (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_trans hCLe (le_mul_of_one_le_right (by positivity) hBaseGe1)
  · -- `B = {0}`: `f 0 = x₀` fixed (`b ∉ L(a, x₀)`, `r_∞(L(a, x₀)) > RB2`), cone-sum bound!
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = {1, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    set x₀ := ψ ⟨0, h0⟩
    have hf00 : f₀ 0 = x₀ := (Finset.mem_filter.mp hf₀).2 ⟨0, h0⟩
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hNe0 : a ≠ x₀ := (hf00 ▸ hG0.2.1).symm
    have hHS0 : RB2 < rInfVec (primVec ((x₀.1 : ℤ) - (a.1 : ℤ), (x₀.2 : ℤ) - (a.2 : ℤ))) := by
      have h1 := primVec_collinear_rInfVec_eq (hf00 ▸ hG0.2.1) hG0.2.2.1 (hf00 ▸ hG0.2.2.2.2.2.2.2.2.2.1)
      rw [h1]; exact hG0.2.2.2.2.2.2.2.2.2.2.2.1
    have hNotColB : ¬ Collinear (Process.toZ a) (Process.toZ x₀) (Process.toZ b) := fun hColB => by
      apply hG0.2.2.2.2.2.2.2.2.1
      exact collinear_trans_of_ne (fun h => hNe0 (toZ_injective h)) hColB (hf00 ▸ hG0.2.2.2.2.2.2.2.2.2.1)
    let S_cone := (primLinePts a x₀).filter fun w₀ =>
      RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (b.1 : ℤ), (w₀.2 : ℤ) - (b.2 : ℤ)))
    have hCardLe : (F_B.card : ℝ) ≤ ∑ w₀ ∈ S_cone, (((primLinePts b w₀).filter fun w₁ => w₁ ≠ b).card : ℝ) := by
      have hPart : F_B.card ≤ ∑ w₀ ∈ S_cone, (F_B.filter fun f => f 1 = w₀).card := by
        have hSub : F_B ⊆ S_cone.biUnion (fun w₀ => F_B.filter fun f => f 1 = w₀) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hfx : f 0 = x₀ := (Finset.mem_filter.mp hf).2 ⟨0, h0⟩
          exact Finset.mem_biUnion.mpr ⟨f 1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx ▸ hGf.2.2.2.2.2.2.2.2.2.1⟩,
             hGf.2.2.2.2.2.2.2.2.2.2.2.2⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFib : ∀ w₀ ∈ S_cone, (F_B.filter fun f => f 1 = w₀).card ≤
          ((primLinePts b w₀).filter fun w₁ => w₁ ≠ b).card := fun w₀ _ => by
        have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f 2) ((F_B.filter fun f => f 1 = w₀) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
          · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2 ⟨0, h0⟩).trans
              ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2 ⟨0, h0⟩).symm
          · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
          · exact hEq
        have hImg : (F_B.filter fun f => f 1 = w₀).image (fun f => f 2) ⊆
            (primLinePts b w₀).filter fun w₁ => w₁ ≠ b := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2
          have hf1 := (Finset.mem_filter.mp hf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hf1 ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.2.1).2.1⟩, hGf.2.2.2.2.1⟩
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
      exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
    have hCone := card_cone_pairs_le (by omega : 1 ≤ n) hRB2 hNe0 hNotColB
    have hEGe : (RB2 : ℝ) ≤ rEuclid (primVec ((x₀.1 : ℤ) - (a.1 : ℤ), (x₀.2 : ℤ) - (a.2 : ℤ))) :=
      le_trans (by exact_mod_cast hHS0.le) (rInfVec_le_rEuclid _)
    have hBr : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
        rEuclid (primVec ((x₀.1 : ℤ) - (a.1 : ℤ), (x₀.2 : ℤ) - (a.2 : ℤ))) ≤
        10 * Real.log (n : ℝ) / (RB2 : ℝ) := by
      have h2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 4 * Real.log (n : ℝ) + 6) hRB2Pos hEGe
      have h3 : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / (RB2 : ℝ) = (4 * Real.log (n : ℝ) + 7) / (RB2 : ℝ) := by ring
      have h4 : (4 * Real.log (n : ℝ) + 7) / (RB2 : ℝ) ≤ 10 * Real.log (n : ℝ) / (RB2 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hRB2Pos.le
      linarith
    have hBase : ((n : ℝ) / (RB2 : ℝ)) * q₁ * w₂ ≤ fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
      unfold fourCycleBaseScale; dsimp only
      have : 0 ≤ (n : ℝ) ^ 2 * w₀ * q₁ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 * w₀ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * (q₁ * w₀ + w₀ + w₂) := by positivity
      nlinarith
    have hMLe : 30 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) * C_wt ^ 2 ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) :=
      le_trans (mul_le_mul_of_nonneg_left hCwtCuLe (by positivity))
        (hPrefC3 (30 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) (by positivity) (by
          have hL1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
          nlinarith only [hL1, hTauGe1, hLogGe2]))
    calc ∑ f ∈ F_B, ∏ i ∈ ({1, 2} : Finset (Fin 3)), wt i (f i)
        ≤ ∑ _f ∈ F_B, (C_wt ^ 2 * q₁ * w₂) := Finset.sum_le_sum fun f hf => by
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
            have hM := mul_le_mul (hWt1 (f 1) hGf.2.2.2.2.2.2.1) (hWt2 (f 2) hGf.2.2.2.2.2.2.2.1)
              (concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell _ 2 (f 2)) (by positivity)
            linarith
      _ = (F_B.card : ℝ) * (C_wt ^ 2 * q₁ * w₂) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (10 * Real.log (n : ℝ) / (RB2 : ℝ))) * (C_wt ^ 2 * q₁ * w₂) :=
          mul_le_mul_of_nonneg_right (le_trans (le_trans hCardLe hCone)
            (mul_le_mul_of_nonneg_left hBr (by positivity))) (by positivity)
      _ = (30 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) * C_wt ^ 2) * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₂) := by ring
      _ ≤ _ := mul_le_mul hMLe hBase (by positivity) (by positivity)
  · -- `B = {1, 2}`: symmetric to `B = {0, 1}`!
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = {0} := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    set z₁ := ψ ⟨1, h1⟩
    have hf0z : f₀ 1 = z₁ := (Finset.mem_filter.mp hf₀).2 ⟨1, h1⟩
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hCard : (F_B.card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
      have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f 0) (F_B : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
        · exact hEq
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨1, h1⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨1, h1⟩).symm
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨2, h2⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨2, h2⟩).symm
      have hSub : F_B.image (fun f => f 0) ⊆ primLinePts a z₁ := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfz : f 1 = z₁ := (Finset.mem_filter.mp hf).2 ⟨1, h1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.1).2.1⟩
      have hC : F_B.card ≤ (primLinePts a z₁).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      exact le_trans (by exact_mod_cast hC)
        (card_primLinePts_le_of_rInf_gt hRB2 (hf0z ▸ hG0.2.2.1).symm (hf0z ▸ hG0.2.2.2.2.2.2.2.2.2.2.2.1))
    have hSum : ∑ f ∈ F_B, ∏ i ∈ ({0} : Finset (Fin 3)), wt i (f i) ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (C_wt * w₀) := by
      calc _ ≤ ∑ _f ∈ F_B, (C_wt * w₀) := Finset.sum_le_sum fun f hf => by
              rw [Finset.prod_singleton]; exact hWt0 (f 0) (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.2.2.2.1
        _ = (F_B.card : ℝ) * (C_wt * w₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
    have h4C : 2 * C_wt ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) :=
      le_trans (by nlinarith only [hCwt1Cu])
        (hPrefC3 2 (by norm_num) (by nlinarith only [hTauGe1, hLogGe2]))
    have hBase : 1 + ((n : ℝ) / (RB2 : ℝ)) * w₀ ≤ fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
      unfold fourCycleBaseScale; dsimp only
      have : 0 ≤ (n : ℝ) ^ 2 * w₀ * q₁ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 * w₀ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * (q₁ * w₀ + q₁ * w₂ + w₂) := by positivity
      nlinarith
    calc _ ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (C_wt * w₀) := hSum
      _ = (2 * C_wt) * (((n : ℝ) / (RB2 : ℝ)) * w₀) + C_wt * w₀ := by ring
      _ ≤ (2 * C_wt) * (((n : ℝ) / (RB2 : ℝ)) * w₀) + (2 * C_wt) * 1 := by nlinarith only [hw₀1, hCwtGe1]
      _ = (2 * C_wt) * (1 + ((n : ℝ) / (RB2 : ℝ)) * w₀) := by ring
      _ ≤ _ := mul_le_mul h4C hBase (by positivity) (by positivity)
  · -- `B = {1}`: `f 1 = z₁` fixed, `(f 0, f 2) ∈ primLinePts a z₁ ×ˢ primLinePts b z₁` (`≤ (2 n / RB2 + 1)²`)!
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = {0, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    set z₁ := ψ ⟨1, h1⟩
    have hf0z : f₀ 1 = z₁ := (Finset.mem_filter.mp hf₀).2 ⟨1, h1⟩
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hCard : (F_B.card : ℝ) ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 := by
      let proj : (Fin 3 → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) := fun f => (f 0, f 2)
      have hInj : Set.InjOn proj (F_B : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
        · exact congrArg Prod.fst hEq
        · exact ((Finset.mem_filter.mp hf₁).2 ⟨1, h1⟩).trans ((Finset.mem_filter.mp hf₂).2 ⟨1, h1⟩).symm
        · exact congrArg Prod.snd hEq
      have hSub : F_B.image proj ⊆ primLinePts a z₁ ×ˢ primLinePts b z₁ := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfz : f 1 = z₁ := (Finset.mem_filter.mp hf).2 ⟨1, h1⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.1).2.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.2.1).2.1⟩⟩
      have hC : F_B.card ≤ (primLinePts a z₁).card * (primLinePts b z₁).card := by
        rw [← Finset.card_image_of_injOn hInj, ← Finset.card_product]; exact Finset.card_le_card hSub
      have hL1 := card_primLinePts_le_of_rInf_gt hRB2 (hf0z ▸ hG0.2.2.1).symm (hf0z ▸ hG0.2.2.2.2.2.2.2.2.2.2.2.1)
      have hL2 := card_primLinePts_le_of_rInf_gt hRB2 (hf0z ▸ hG0.2.2.2.1).symm (hf0z ▸ hG0.2.2.2.2.2.2.2.2.2.2.2.2)
      have hC' : (F_B.card : ℝ) ≤ ((primLinePts a z₁).card : ℝ) * ((primLinePts b z₁).card : ℝ) := by exact_mod_cast hC
      have hM := mul_le_mul hL1 hL2 (Nat.cast_nonneg _) (by positivity)
      linarith [show (2 * (n : ℝ) / (RB2 : ℝ) + 1) * (2 * (n : ℝ) / (RB2 : ℝ) + 1) = (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 by ring]
    have h4C : 4 * C_wt ^ 2 ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) :=
      le_trans (by nlinarith only [hCwtCuLe])
        (hPrefC3 4 (by norm_num) (by nlinarith only [hTauGe1, hLogGe2]))
    have hBase : 1 + ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) + (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂ ≤
        fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
      unfold fourCycleBaseScale; dsimp only
      have : 0 ≤ (n : ℝ) ^ 2 * w₀ * q₁ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * q₁ * (w₀ + w₂) := by positivity
      nlinarith
    have hExpand : (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 * (C_wt ^ 2 * w₀ * w₂) ≤
        (4 * C_wt ^ 2) * (1 + ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) + (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) := by
      have hProd : w₀ * w₂ ≤ 1 := by nlinarith only [hw₀0, hw₂0, hw₀1, hw₂1]
      have hW : w₀ * w₂ ≤ w₀ + w₂ := by nlinarith only [hw₀0, hw₂0, hw₀1, hw₂1]
      have hBaseIn : (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 * (w₀ * w₂) ≤
          4 * (1 + ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) + (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) := by
        have hEqL : (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 * (w₀ * w₂) =
            4 * (((n : ℝ) / (RB2 : ℝ)) ^ 2 * (w₀ * w₂)) + 4 * ((n : ℝ) / (RB2 : ℝ)) * (w₀ * w₂) + (w₀ * w₂) := by ring
        have hMid : 4 * ((n : ℝ) / (RB2 : ℝ)) * (w₀ * w₂) ≤ 4 * ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
        linarith only [hEqL, hProd, hMid]
      have hM := mul_le_mul_of_nonneg_left hBaseIn (sq_nonneg C_wt)
      have hL : C_wt ^ 2 * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 * (w₀ * w₂)) =
          (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 * (C_wt ^ 2 * w₀ * w₂) := by ring
      have hR : C_wt ^ 2 * (4 * (1 + ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) + (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂)) =
          (4 * C_wt ^ 2) * (1 + ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) + (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) := by ring
      linarith only [hM, hL, hR]
    calc ∑ f ∈ F_B, ∏ i ∈ ({0, 2} : Finset (Fin 3)), wt i (f i)
        ≤ ∑ _f ∈ F_B, (C_wt ^ 2 * w₀ * w₂) := Finset.sum_le_sum fun f hf => by
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
            have hM := mul_le_mul (hWt0 (f 0) hGf.2.2.2.2.2.1) (hWt2 (f 2) hGf.2.2.2.2.2.2.2.1)
              (concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell _ 2 (f 2)) (by positivity)
            linarith
      _ = (F_B.card : ℝ) * (C_wt ^ 2 * w₀ * w₂) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) ^ 2 * (C_wt ^ 2 * w₀ * w₂) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ ≤ (4 * C_wt ^ 2) * (1 + ((n : ℝ) / (RB2 : ℝ)) * (w₀ + w₂) + (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) := hExpand
      _ ≤ _ := mul_le_mul h4C hBase (by positivity) (by positivity)
  · -- `B = {2}`: symmetric to `B = {0}`!
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    set x₂ := ψ ⟨2, h2⟩
    have hf02 : f₀ 2 = x₂ := (Finset.mem_filter.mp hf₀).2 ⟨2, h2⟩
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hNe2 : b ≠ x₂ := (hf02 ▸ hG0.2.2.2.2.1).symm
    have hHS2 : RB2 < rInfVec (primVec ((x₂.1 : ℤ) - (b.1 : ℤ), (x₂.2 : ℤ) - (b.2 : ℤ))) := by
      have h1 := primVec_collinear_rInfVec_eq (hf02 ▸ hG0.2.2.2.2.1) hG0.2.2.2.1 (hf02 ▸ hG0.2.2.2.2.2.2.2.2.2.2.1)
      rw [h1]; exact hG0.2.2.2.2.2.2.2.2.2.2.2.2
    have hNotColA : ¬ Collinear (Process.toZ b) (Process.toZ x₂) (Process.toZ a) := fun hColA => by
      apply hG0.2.2.2.2.2.2.2.2.1
      exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hNe2 (toZ_injective h)) hColA
        (hf02 ▸ hG0.2.2.2.2.2.2.2.2.2.2.1))).1
    let S_cone := (primLinePts b x₂).filter fun w₀ =>
      RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ)))
    have hCardLe : (F_B.card : ℝ) ≤ ∑ w₀ ∈ S_cone, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ) := by
      have hPart : F_B.card ≤ ∑ w₀ ∈ S_cone, (F_B.filter fun f => f 1 = w₀).card := by
        have hSub : F_B ⊆ S_cone.biUnion (fun w₀ => F_B.filter fun f => f 1 = w₀) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hfx : f 2 = x₂ := (Finset.mem_filter.mp hf).2 ⟨2, h2⟩
          exact Finset.mem_biUnion.mpr ⟨f 1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx ▸ hGf.2.2.2.2.2.2.2.2.2.2.1⟩,
             hGf.2.2.2.2.2.2.2.2.2.2.2.1⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFib : ∀ w₀ ∈ S_cone, (F_B.filter fun f => f 1 = w₀).card ≤
          ((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card := fun w₀ _ => by
        have hInj : Set.InjOn (fun f : Fin 3 → Fin n × Fin n => f 0) ((F_B.filter fun f => f 1 = w₀) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
          · exact hEq
          · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
          · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2 ⟨2, h2⟩).trans
              ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2 ⟨2, h2⟩).symm
        have hImg : (F_B.filter fun f => f 1 = w₀).image (fun f => f 0) ⊆
            (primLinePts a w₀).filter fun w₁ => w₁ ≠ a := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2
          have hf1 := (Finset.mem_filter.mp hf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hf1 ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.1).2.1⟩, hGf.2.1⟩
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
      exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
    have hCone := card_cone_pairs_le (by omega : 1 ≤ n) hRB2 hNe2 hNotColA
    have hEGe : (RB2 : ℝ) ≤ rEuclid (primVec ((x₂.1 : ℤ) - (b.1 : ℤ), (x₂.2 : ℤ) - (b.2 : ℤ))) :=
      le_trans (by exact_mod_cast hHS2.le) (rInfVec_le_rEuclid _)
    have hBr : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
        rEuclid (primVec ((x₂.1 : ℤ) - (b.1 : ℤ), (x₂.2 : ℤ) - (b.2 : ℤ))) ≤
        10 * Real.log (n : ℝ) / (RB2 : ℝ) := by
      have h2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 4 * Real.log (n : ℝ) + 6) hRB2Pos hEGe
      have h3 : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / (RB2 : ℝ) = (4 * Real.log (n : ℝ) + 7) / (RB2 : ℝ) := by ring
      have h4 : (4 * Real.log (n : ℝ) + 7) / (RB2 : ℝ) ≤ 10 * Real.log (n : ℝ) / (RB2 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hRB2Pos.le
      linarith
    have hBase : ((n : ℝ) / (RB2 : ℝ)) * w₀ * q₁ ≤ fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
      unfold fourCycleBaseScale; dsimp only
      have : 0 ≤ (n : ℝ) ^ 2 * w₀ * q₁ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 * w₀ * w₂ := by positivity
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * (q₁ * w₂ + w₀ + w₂) := by positivity
      nlinarith
    have hMLe : 30 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) * C_wt ^ 2 ≤ (n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0) :=
      le_trans (mul_le_mul_of_nonneg_left hCwtCuLe (by positivity))
        (hPrefC3 (30 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) (by positivity) (by
          have hL1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
          nlinarith only [hL1, hTauGe1, hLogGe2]))
    calc ∑ f ∈ F_B, ∏ i ∈ ({0, 1} : Finset (Fin 3)), wt i (f i)
        ≤ ∑ _f ∈ F_B, (C_wt ^ 2 * w₀ * q₁) := Finset.sum_le_sum fun f hf => by
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
            have hM := mul_le_mul (hWt0 (f 0) hGf.2.2.2.2.2.1) (hWt1 (f 1) hGf.2.2.2.2.2.2.1)
              (concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell _ 1 (f 1)) (by positivity)
            linarith
      _ = (F_B.card : ℝ) * (C_wt ^ 2 * w₀ * q₁) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (10 * Real.log (n : ℝ) / (RB2 : ℝ))) * (C_wt ^ 2 * w₀ * q₁) :=
          mul_le_mul_of_nonneg_right (le_trans (le_trans hCardLe hCone)
            (mul_le_mul_of_nonneg_left hBr (by positivity))) (by positivity)
      _ = (30 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) * C_wt ^ 2) * (((n : ℝ) / (RB2 : ℝ)) * w₀ * q₁) := by ring
      _ ≤ _ := mul_le_mul hMLe hBase (by positivity) (by positivity)
  · -- `B = ∅`: direct `card_fourCycle_triples_le`!
    have hSD : (Finset.univ : Finset (Fin 3)) \ B = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1, h2]
    unfold preExtS; change ∑ f ∈ F_B, _ ≤ _; rw [hSD]
    let W_off : Finset (Fin n × Fin n) := Finset.univ.filter fun w => ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ w)
    have hCardLe : (F_B.card : ℝ) ≤ ∑ w ∈ W_off,
        (((primLinePts a w).filter fun p => p ≠ a).card : ℝ) *
        (((primLinePts b w).filter fun p => p ≠ b).card : ℝ) := by
      have hPart : F_B.card ≤ ∑ w ∈ W_off, (F_B.filter fun f => f 1 = w).card := by
        have hSub : F_B ⊆ W_off.biUnion (fun w => F_B.filter fun f => f 1 = w) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          exact Finset.mem_biUnion.mpr ⟨f 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGf.2.2.2.2.2.2.2.2.1⟩,
            Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFib : ∀ w ∈ W_off, (F_B.filter fun f => f 1 = w).card ≤
          ((primLinePts a w).filter fun p => p ≠ a).card * ((primLinePts b w).filter fun p => p ≠ b).card := fun w _ => by
        let proj : (Fin 3 → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) := fun f => (f 0, f 2)
        have hInj : Set.InjOn proj ((F_B.filter fun f => f 1 = w) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq; funext i; fin_cases i
          · exact congrArg Prod.fst hEq
          · exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
          · exact congrArg Prod.snd hEq
        have hImg : (F_B.filter fun f => f 1 = w).image proj ⊆
            ((primLinePts a w).filter fun p => p ≠ a) ×ˢ ((primLinePts b w).filter fun p => p ≠ b) := by
          intro p hp; rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2
          have hf1 := (Finset.mem_filter.mp hf).2
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
               hf1 ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.1).2.1⟩, hGf.2.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
               hf1 ▸ (collinear_symm_123 hGf.2.2.2.2.2.2.2.2.2.2.1).2.1⟩, hGf.2.2.2.2.1⟩⟩
        rw [← Finset.card_image_of_injOn hInj, ← Finset.card_product]; exact Finset.card_le_card hImg
      exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
    have h4c := card_fourCycle_triples_le hn8 a b
    have hBase : ((n : ℝ) ^ 2) * w₀ * q₁ * w₂ ≤ fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂ := by
      unfold fourCycleBaseScale; dsimp only
      have : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (w₀ + w₂) := by positivity
      have : 0 ≤ (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂ := by positivity
      linarith
    calc ∑ f ∈ F_B, ∏ i : Fin 3, wt i (f i)
        ≤ ∑ _f ∈ F_B, (C_wt ^ 3 * w₀ * q₁ * w₂) := Finset.sum_le_sum fun f hf => by
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Fin.prod_univ_three]
            have hM12 := mul_le_mul (hWt0 (f 0) hGf.2.2.2.2.2.1) (hWt1 (f 1) hGf.2.2.2.2.2.2.1)
              (concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell _ 1 (f 1)) (by positivity)
            have hM := mul_le_mul hM12 (hWt2 (f 2) hGf.2.2.2.2.2.2.2.1)
              (concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCell _ 2 (f 2)) (by positivity)
            linarith
      _ = (F_B.card : ℝ) * (C_wt ^ 3 * w₀ * q₁ * w₂) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16000 * ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) * (C_wt ^ 3 * w₀ * q₁ * w₂) :=
          mul_le_mul_of_nonneg_right (le_trans hCardLe h4c) (by positivity)
      _ = (16000 * C_wt ^ 3 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2) * (((n : ℝ) ^ 2) * w₀ * q₁ * w₂) := by ring
      _ ≤ _ := mul_le_mul hPref hBase (by positivity) (by positivity)

/-! ### 4. Concrete Pre-Extension Failure Rules & Discharged Super-Polynomial Tail -/

/-- Failure rule `ruleExtUnpinnedPathBridge`: fires if ANY unpinned simple-path bridge of length
    `ℓ ∈ [Lblk, Mstk]` between `x₀ ≠ x_ℓ` exceeds `n^{0.005 * certEps0} * bridgeBaseScale`! -/
def ruleExtUnpinnedPathBridge {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let p := certScheduleBaseActual
    let st := pref (Fin.last k.1)
    ∃ (ℓ : ℕ) (_hL : p.Lblk ≤ ℓ) (_hM : ℓ ≤ p.Mstk) (x₀ x_ℓ : Fin n × Fin n),
      x₀ ≠ x_ℓ ∧
      ∃ (midPlaced : Fin ℓ → Bool) (cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell p.R0),
        (∀ i : Fin (2 * ℓ - 1), cellOf i ∈ paperRefinedCellFinset p.R0 M_dir) ∧
        (∀ i : Fin (2 * ℓ - 1), bridgeIsPl midPlaced i = false →
          paperRefinedCellIsLive p.R0 (cellOf i) ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 (cellOf i)) ∧
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k.1 ℓ midPlaced cellOf <
          ((preExtRealized (bridgeFamily hn p.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf)
            (bridgeIsPl midPlaced) st).card : ℝ)

/-- Failure rule `ruleExtConeClosing`: fires if ANY `m = 2` off-line cone-closing family
    exceeds `n^{0.005 * certEps0} * coneBaseScale`! -/
def ruleExtConeClosing {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let p := certScheduleBaseActual
    let st := pref (Fin.last k.1)
    ∃ (a p₁ p₂ : Fin n × Fin n), p₁ ≠ p₂ ∧ ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) ∧
      ∃ (isPl : Fin 2 → Bool) (c₀ c₁ : PaperRefinedCell p.R0),
        c₀ ∈ paperRefinedCellFinset p.R0 M_dir ∧ c₁ ∈ paperRefinedCellFinset p.R0 M_dir ∧
        (isPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
        (isPl 1 = false → paperRefinedCellIsLive p.R0 c₁ ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 k.1 p₁ p₂ isPl c₀ c₁ <
          ((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂ c₀ c₁) isPl st).card : ℝ)

/-- Failure rule `ruleExtFourCycleBridge`: fires if ANY `m = 3` 4-cycle / closed-pendant bridge family
    exceeds `n^{0.005 * certEps0} * fourCycleBaseScale`! -/
def ruleExtFourCycleBridge {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let p := certScheduleBaseActual
    let st := pref (Fin.last k.1)
    ∃ (a b : Fin n × Fin n), a ≠ b ∧
      ∃ (midPlaced : Fin 2 → Bool) (c₀ c₁ c₂ : PaperRefinedCell p.R0),
        c₀ ∈ paperRefinedCellFinset p.R0 M_dir ∧ c₁ ∈ paperRefinedCellFinset p.R0 M_dir ∧
        c₂ ∈ paperRefinedCellFinset p.R0 M_dir ∧
        (midPlaced 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
        (paperRefinedCellIsLive p.R0 c₁ ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
        (midPlaced 1 = false → paperRefinedCellIsLive p.R0 c₂ ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 c₂) ∧
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 k.1 midPlaced c₀ c₁ c₂ <
          ((preExtRealized (fourCycleBridgeFamily hn p.R0 M_dir RB2 a b c₀ c₁ c₂)
            (fourCycleIsPl midPlaced) st).card : ℝ)

/-- **Composite Pre-Extension Rule (`ruleExtPreExtActual`)**:
    Combines unpinned path bridges, cone-closings, and 4-cycle/pendant bridges into ONE rule
    plugged alongside `ruleExtHighSlopeLineRes` into `rExtExtra` of `ConcreteExtFinalDischarge`! -/
def ruleExtPreExtActual {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule (ruleExtUnpinnedPathBridge hn M_dir RB2)
    (orFailureRule (ruleExtConeClosing hn M_dir RB2) (ruleExtFourCycleBridge hn M_dir RB2))

/-- Explicit super-polynomial tail upper bound for `ruleExtPreExtActual`. -/
noncomputable def extPreExtActualTailBound (M_dir n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let m_cap : ℕ := 2 * p.Mstk + 1
  let L_max : ℕ := 3 * m_cap * (Nat.clog 2 n + 2) + 10
  let C_cell : ℕ := (paperRefinedCellFinset p.R0 M_dir).card + 1
  let K_tot : ℝ :=
    (2 * (n : ℝ) + 1) *
      (((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) +
       (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) +
       (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3))
  K_tot * (3 * (preExtCallCount n L_max m_cap : ℝ) * (1 / 4 : ℝ) ^ (extMomentOrder n))

theorem tendsto_extPreExtActualTailBound_zero (M_dir : ℕ) :
    Tendsto (extPreExtActualTailBound M_dir) atTop (nhds 0) := by
  let p := certScheduleBaseActual
  let m_cap : ℕ := 2 * p.Mstk + 1
  let C_cell : ℕ := (paperRefinedCellFinset p.R0 M_dir).card + 1
  let A_coef : ℝ :=
    3 * ((p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) + 4 * (C_cell : ℝ) ^ 2 + 4 * (C_cell : ℝ) ^ 3) *
      (3 * ((8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10) : ℕ) : ℝ) ^ m_cap)
  let deg : ℕ := 7 + (2 * m_cap + 3) * m_cap
  have hBound : ∀ᶠ n in atTop,
      0 ≤ extPreExtActualTailBound M_dir n ∧
      extPreExtActualTailBound M_dir n ≤ A_coef * ((n : ℝ) ^ deg) * Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with n hn8
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
    have h4 : (1 / 4 : ℝ) ^ extMomentOrder n ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
      have hLn4 : (1 : ℝ) ≤ Real.log 4 := by
        have hE4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE4
      have hS : (Real.log (n : ℝ)) ^ 2 ≤ (extMomentOrder n : ℝ) := by
        unfold extMomentOrder; exact le_trans (Nat.le_ceil _) (by norm_cast; omega)
      have hEq : (1 / 4 : ℝ) ^ extMomentOrder n = Real.exp (-((extMomentOrder n : ℝ) * Real.log 4)) := by
        rw [one_div, inv_pow, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
      rw [hEq]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (Real.log (n : ℝ))]
    set L_max : ℕ := 3 * m_cap * (Nat.clog 2 n + 2) + 10
    have hClogLeN : Nat.clog 2 n ≤ n := by
      have h1 : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact Nat.clog_le_of_le_pow h1
    have hLmaxLe : L_max ≤ (6 * m_cap + 10) * n := by
      dsimp only [L_max]
      have : 3 * m_cap * (Nat.clog 2 n + 2) ≤ 3 * m_cap * (2 * n) :=
        Nat.mul_le_mul_left _ (by omega)
      have : 10 ≤ 10 * n := by omega
      nlinarith
    have hCallLe : (preExtCallCount n L_max m_cap : ℝ) ≤
        (((8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10) : ℕ) : ℝ) ^ m_cap) *
          ((n : ℝ) ^ ((2 * m_cap + 3) * m_cap)) := by
      have h1 := preExtCallCount_le_pow (n := n) (L_max := L_max) (by omega) (by dsimp [L_max]; omega) m_cap
      have h2 : 8 * 2 ^ m_cap * (m_cap + 2) * L_max * n ^ (2 * m_cap + 2) ≤
          (8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10)) * n ^ (2 * m_cap + 3) := by
        calc _ ≤ 8 * 2 ^ m_cap * (m_cap + 2) * ((6 * m_cap + 10) * n) * n ^ (2 * m_cap + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLmaxLe)
          _ = (8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10)) * (n * n ^ (2 * m_cap + 2)) := by ring
          _ = _ := by rw [← pow_succ']
      have h3 : preExtCallCount n L_max m_cap ≤
          ((8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10)) * n ^ (2 * m_cap + 3)) ^ m_cap :=
        le_trans h1 (Nat.pow_le_pow_left h2 m_cap)
      have h4' : (preExtCallCount n L_max m_cap : ℝ) ≤
          (((8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10) : ℕ) : ℝ) * (n : ℝ) ^ (2 * m_cap + 3)) ^ m_cap := by
        exact_mod_cast h3
      rwa [mul_pow, ← pow_mul] at h4'
    constructor
    · unfold extPreExtActualTailBound; positivity
    · unfold extPreExtActualTailBound
      have hN4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by decide)
      have hK : (2 * (n : ℝ) + 1) *
            (((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) +
             (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) +
             (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3)) ≤
          (3 * ((p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) + 4 * (C_cell : ℝ) ^ 2 + 4 * (C_cell : ℝ) ^ 3)) *
            (n : ℝ) ^ 7 := by
        have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith
        have hIn : ((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) +
              (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) + (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3) ≤
            ((p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) + 4 * (C_cell : ℝ) ^ 2 + 4 * (C_cell : ℝ) ^ 3) *
              (n : ℝ) ^ 6 := by
          have hA : (p.Mstk + 1 : ℝ) * (n : ℝ) ^ 4 * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) ≤
              (p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) * (n : ℝ) ^ 6 := by
            have := mul_le_mul_of_nonneg_left hN4 (by positivity : 0 ≤ (p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk))
            linarith
          have hC : (n : ℝ) ^ 4 * 4 * (C_cell : ℝ) ^ 3 ≤ 4 * (C_cell : ℝ) ^ 3 * (n : ℝ) ^ 6 := by
            have := mul_le_mul_of_nonneg_left hN4 (by positivity : 0 ≤ 4 * (C_cell : ℝ) ^ 3)
            linarith
          linarith
        have hM := mul_le_mul h2n1 hIn (by positivity) (by positivity)
        have hEq7 : (3 * (n : ℝ)) * (((p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) +
            4 * (C_cell : ℝ) ^ 2 + 4 * (C_cell : ℝ) ^ 3) * (n : ℝ) ^ 6) =
            (3 * ((p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) + 4 * (C_cell : ℝ) ^ 2 + 4 * (C_cell : ℝ) ^ 3)) *
            (n : ℝ) ^ 7 := by ring
        linarith
      have hTail := mul_le_mul (mul_le_mul_of_nonneg_left hCallLe (by norm_num : (0 : ℝ) ≤ 3)) h4
        (by positivity) (by positivity)
      have hAll := mul_le_mul hK hTail (by positivity) (by positivity)
      have hPowDeg : (n : ℝ) ^ 7 * (n : ℝ) ^ ((2 * m_cap + 3) * m_cap) = (n : ℝ) ^ deg := by
        rw [← pow_add]
      have hRearr :
          (3 * ((p.Mstk + 1 : ℝ) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk) + 4 * (C_cell : ℝ) ^ 2 + 4 * (C_cell : ℝ) ^ 3)) *
            (n : ℝ) ^ 7 *
            (3 * ((((8 * 2 ^ m_cap * (m_cap + 2) * (6 * m_cap + 10) : ℕ) : ℝ) ^ m_cap) *
              (n : ℝ) ^ ((2 * m_cap + 3) * m_cap)) * Real.exp (-(Real.log (n : ℝ)) ^ 2)) =
          A_coef * (n : ℝ) ^ deg * Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
        dsimp only [A_coef]; rw [← hPowDeg]; ring
      linarith only [hAll, hRearr]
  exact squeeze_zero' (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2)
    (tendsto_poly_mul_exp_neg_sq_log_zero A_coef deg)

set_option maxHeartbeats 1200000 in
/-- **DISCHARGED SUPER-POLYNOMIAL TAIL FOR `ruleExtPreExtActual`**:
    Discharges ALL three pre-extension families (unpinned path bridges `ℓ ∈ [Lblk, Mstk]`,
    cone-closings `m = 2`, and 4-cycle/pendant bridges `m = 3`) in ONE theorem directly via
    `concretePaperSpecFull_preExt_engine`! -/
theorem concretePaperSpecFull_extPreExtActual_tail_discharged
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
              certScheduleBaseActual.C0 165000 certScheduleBaseActual.eta1 k c) :
    ∃ N_preExt : ℕ, 8 ≤ N_preExt ∧ ∀ n ≥ N_preExt, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N) (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u *
                (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        let rPE := ruleExtPreExtActual hn M_dir RB2
        μ.probOf (fun ω => prefixStop rPE ω ≤ N ∧ prefixStop rPE ω ≤ prefixStop rStop ω) ≤
          extPreExtActualTailBound M_dir n := by
  let p := certScheduleBaseActual
  let m_cap : ℕ := 2 * p.Mstk + 1
  obtain ⟨c_cell, hcCellPos, N_eng, hNeng8, hEng⟩ :=
    concretePaperSpecFull_preExt_engine hM hDiv80k hMSize hNqSl3 hQSlLive m_cap (by dsimp [m_cap]; omega)
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hMstkPos : 0 < p.Mstk := lt_of_lt_of_le (by decide) p.Mstk_ge_20
  -- Choose `N_tau`, `N_const`, `N_loc`, `N_rb2`:
  let δ_tau : ℝ := ((1 / 1000 : ℝ) * certEps0) / (4 * (p.Mstk : ℝ))
  have hδTauPos : 0 < δ_tau := by dsimp only [δ_tau]; positivity
  obtain ⟨N_tau0, _, hNTau0⟩ := exists_N_tauMax_le_rpow (δ := δ_tau) hδTauPos
  obtain ⟨N_4, hN4⟩ := exists_N_rpow_ge (δ := (1 : ℝ)) zero_lt_one (4 : ℝ)
  let C0_wt : ℝ := max (8 / c_cell) 3
  obtain ⟨N_const, hNconst⟩ := exists_N_rpow_ge (δ := (1 / 1000 : ℝ) * certEps0) (by positivity)
    ((24 * C0_wt) ^ (2 * p.Mstk))
  obtain ⟨N_loc, _, hNloc⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16000 * C0_wt ^ 3) (δ := (2 / 1000 : ℝ) * certEps0) (by positivity) 2
  obtain ⟨N_rb2, hNrb2⟩ := exists_N_rpow_ge (δ := p.eta1) p.eta1_pos (2 : ℝ)
  let N_preExt : ℕ := max (max N_eng (max N_qSl N_tau0)) (max (max N_4 N_const) (max N_loc N_rb2))
  refine ⟨N_preExt, le_trans hNeng8 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  have hnEng : N_eng ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnQSl : N_qSl ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnTau : N_tau0 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnConst : N_const ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnLoc : N_loc ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnRb2 : N_rb2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hn8 : 8 ≤ n := le_trans hNeng8 hnEng
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro p' N RB2 spec μ rExtExtra rStop δ_Y hδ0 hδCal hCovCore hCovExt hB3Pt rPE
  have hRB2Ge1 : 1 ≤ RB2 := by
    have h1 := hNrb2 n hnRb2
    have hFl := Nat.sub_one_lt_floor ((n : ℝ) ^ p.eta1)
    have hR : (1 : ℝ) ≤ (RB2 : ℝ) := by dsimp only [RB2]; linarith
    exact_mod_cast hR
  -- Verify `hTauSmall`, `hConstSmall`, `hSmallCone`, `hSmall4c`:
  have hTau1 : (tauMax (4 * n ^ 2) : ℝ) ≤ (n : ℝ) ^ (((1 / 1000 : ℝ) * certEps0) / (p.Mstk : ℝ)) := by
    have h4n2 : N_tau0 ≤ 4 * n ^ 2 := le_trans hnTau (by nlinarith)
    have hT := hNTau0 (4 * n ^ 2) h4n2
    have h4Le : ((4 * n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
      have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      have hSq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h8]
      have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      push_cast; nlinarith only [hSq, h4]
    have hPow := Real.rpow_le_rpow (by positivity) h4Le hδTauPos.le
    rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hnPos.le, Nat.cast_ofNat] at hPow
    have hEqE : (4 : ℝ) * δ_tau = ((1 / 1000 : ℝ) * certEps0) / (p.Mstk : ℝ) := by
      dsimp only [δ_tau]; field_simp [(Nat.cast_pos.mpr hMstkPos).ne'] <;> ring
    rw [hEqE] at hPow; exact le_trans hT hPow
  have hTauMstk : (tauMax (4 * n ^ 2) : ℝ) ^ p.Mstk ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau1 p.Mstk
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) p.Mstk, ← Real.rpow_mul hnPos.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hMstkPos.ne')] at h1
    exact h1
  have hTauSingle : (tauMax (4 * n ^ 2) : ℝ) ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
    le_trans hTau1 (Real.rpow_le_rpow_of_exponent_le hn1
      (div_le_self (by positivity) (by exact_mod_cast hMstkPos)))
  have hConstSmall : (24 * C0_wt) ^ (2 * p.Mstk) ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
    hNconst n hnConst
  have hSmall4c : 16000 * C0_wt ^ 3 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0) := by
    have hL := hNloc n hnLoc
    calc 16000 * C0_wt ^ 3 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ 2
        = (16000 * C0_wt ^ 3 * (Real.log (n : ℝ)) ^ 2) * (tauMax (4 * n ^ 2) : ℝ) := by ring
      _ ≤ (n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) :=
          mul_le_mul hL hTauSingle (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hSmallCone : 30 * C0_wt ^ 2 * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((3 / 1000 : ℝ) * certEps0) := by
    have hC0Ge3 : 3 ≤ C0_wt := le_max_right _ _
    have hLogGe1 : 1 ≤ Real.log (n : ℝ) := by
      have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_three.le (by exact_mod_cast (show 3 ≤ n by omega))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
    have hLe : 30 * C0_wt ^ 2 * Real.log (n : ℝ) ≤ 16000 * C0_wt ^ 3 * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : C0_wt ^ 2 ≤ C0_wt ^ 3 := by nlinarith
      have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg C0_wt]
    exact le_trans (by
      have := mul_le_mul_of_nonneg_right hLe (Nat.cast_nonneg (α := ℝ) (tauMax (4 * n ^ 2)))
      linarith) hSmall4c
  -- Engine instance at `n`:
  have hEngN := hEng n hnEng hn rExtExtra rStop δ_Y hδ0 hδCal hCovCore hCovExt hB3Pt
  set L_max : ℕ := 3 * m_cap * (Nat.clog 2 n + 2) + 10
  set pUnit : ℝ := 3 * (preExtCallCount n L_max m_cap : ℝ) * (1 / 4 : ℝ) ^ (extMomentOrder n)
  have hpUnit0 : 0 ≤ pUnit := by dsimp only [pUnit]; positivity
  -- Split `rPE` into its 3 component rules via union bound!
  let r1 := ruleExtUnpinnedPathBridge hn M_dir RB2
  let r2 := ruleExtConeClosing hn M_dir RB2
  let r3 := ruleExtFourCycleBridge hn M_dir RB2
  have hSplit3 : μ.probOf (fun ω => prefixStop rPE ω ≤ N ∧ prefixStop rPE ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => prefixStop r1 ω ≤ N ∧ prefixStop r1 ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop r2 ω ≤ N ∧ prefixStop r2 ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop r3 ω ≤ N ∧ prefixStop r3 ω ≤ prefixStop rStop ω) := by
    have hSub : μ.probOf (fun ω => prefixStop rPE ω ≤ N ∧ prefixStop rPE ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω =>
          (prefixStop r1 ω ≤ N ∧ prefixStop r1 ω ≤ prefixStop rStop ω) ∨
          (prefixStop r2 ω ≤ N ∧ prefixStop r2 ω ≤ prefixStop rStop ω) ∨
          (prefixStop r3 ω ≤ N ∧ prefixStop r3 ω ≤ prefixStop rStop ω)) :=
      μ.probOf_mono fun ω ⟨hLN, hLLe⟩ => by
        have hEq : prefixStop rPE ω = min (prefixStop r1 ω) (min (prefixStop r2 ω) (prefixStop r3 ω)) := by
          dsimp only [rPE, ruleExtPreExtActual, r1, r2, r3]
          rw [prefixStop_orFailureRule, prefixStop_orFailureRule]
        rw [hEq] at hLN hLLe
        rcases min_cases (prefixStop r1 ω) (min (prefixStop r2 ω) (prefixStop r3 ω)) with ⟨hM1, _⟩ | ⟨hM1, _⟩
        · left; rw [hM1] at hLN hLLe; exact ⟨hLN, hLLe⟩
        · rcases min_cases (prefixStop r2 ω) (prefixStop r3 ω) with ⟨hM2, _⟩ | ⟨hM2, _⟩
          · right; left; rw [hM1, hM2] at hLN hLLe; exact ⟨hLN, hLLe⟩
          · right; right; rw [hM1, hM2] at hLN hLLe; exact ⟨hLN, hLLe⟩
    have hU1 := μ.probOf_or_le (fun ω => prefixStop r1 ω ≤ N ∧ prefixStop r1 ω ≤ prefixStop rStop ω)
      (fun ω => (prefixStop r2 ω ≤ N ∧ prefixStop r2 ω ≤ prefixStop rStop ω) ∨
        (prefixStop r3 ω ≤ N ∧ prefixStop r3 ω ≤ prefixStop rStop ω))
    have hU2 := μ.probOf_or_le (fun ω => prefixStop r2 ω ≤ N ∧ prefixStop r2 ω ≤ prefixStop rStop ω)
      (fun ω => prefixStop r3 ω ≤ N ∧ prefixStop r3 ω ≤ prefixStop rStop ω)
    linarith only [hSub, hU1, hU2]
  have hQSlRpow : ∀ c, paperRefinedCellIsLive p.R0 c → ∀ k ≤ N, k ≤ paperRefinedCellExitTick n p.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c := fun c hc k hkN hkEx => by
    have h1 := hQSlLive n hnQSl hn c hc k hkN hkEx
    rw [Real.rpow_def_of_pos hnPos]
    have hEq : Real.log (n : ℝ) * -(1 - (96 / 100 : ℝ) * certEps0) =
        -((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)) := by ring
    rw [hEq]; simpa only [concreteQSlCell, certScheduleBaseActual_uMax] using h1
  set C_cell : ℕ := (paperRefinedCellFinset p.R0 M_dir).card + 1
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    have hFl : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
    push_cast; nlinarith
  -- Bound 1: `ruleExtUnpinnedPathBridge`!
  have hProb1 : μ.probOf (fun ω => prefixStop r1 ω ≤ N ∧ prefixStop r1 ω ≤ prefixStop rStop ω) ≤
      (2 * (n : ℝ) + 1) * ((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) * pUnit := by
    let Idx1 := Σ ℓ : Fin (p.Mstk + 1), Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) ×
      (Fin ℓ.1 → Bool) × (Fin (2 * ℓ.1 - 1) → {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir})
    have hCov1 : μ.probOf (fun ω => prefixStop r1 ω ≤ N ∧ prefixStop r1 ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω => ∃ idx : Idx1,
          let ℓ := idx.1.1; let kF := idx.2.1; let x₀ := idx.2.2.1; let x_ℓ := idx.2.2.2.1
          let midPl := idx.2.2.2.2.1; let cellOf := fun i => (idx.2.2.2.2.2 i).1
          p.Lblk ≤ ℓ ∧ x₀ ≠ x_ℓ ∧
          (∀ i, bridgeIsPl midPl i = false →
            paperRefinedCellIsLive p.R0 (cellOf i) ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 (cellOf i)) ∧
          kF.1 ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 kF.1 ℓ midPl cellOf <
            ((preExtRealized (bridgeFamily hn p.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf)
              (bridgeIsPl midPl) (ω kF)).card : ℝ)) := by
      refine μ.probOf_mono fun ω ⟨hLN, hLLe⟩ => ?_
      rcases (firstFailure_le_iff (fun j => r1 j (pathPrefix ω j))
        ⟨prefixStop r1 ω, Nat.lt_succ_of_le hLN⟩).mp le_rfl with
        ⟨kF, hkLe, ℓ, hL, hM, x₀, x_ℓ, hx, midPl, cellOf, hInC, hLive, hGt⟩
      have hPt : pathPrefix ω kF (Fin.last kF.1) = ω kF := by unfold pathPrefix; congr 1
      rw [hPt] at hGt
      exact ⟨⟨⟨ℓ, Nat.lt_succ_of_le hM⟩, kF, x₀, x_ℓ, midPl, fun i => ⟨cellOf i, hInC i⟩⟩,
        hL, hx, hLive, le_trans (Fin.le_iff_val_le_val.mp hkLe) hLLe, hGt⟩
    have hEach1 : ∀ idx : Idx1, μ.probOf (fun ω =>
          let ℓ := idx.1.1; let kF := idx.2.1; let x₀ := idx.2.2.1; let x_ℓ := idx.2.2.2.1
          let midPl := idx.2.2.2.2.1; let cellOf := fun i => (idx.2.2.2.2.2 i).1
          p.Lblk ≤ ℓ ∧ x₀ ≠ x_ℓ ∧
          (∀ i, bridgeIsPl midPl i = false →
            paperRefinedCellIsLive p.R0 (cellOf i) ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 (cellOf i)) ∧
          kF.1 ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 kF.1 ℓ midPl cellOf <
            ((preExtRealized (bridgeFamily hn p.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf)
              (bridgeIsPl midPl) (ω kF)).card : ℝ)) ≤ pUnit := by
      rintro ⟨⟨ℓ, hℓLt⟩, kF, x₀, x_ℓ, midPl, cellSub⟩
      set cellOf := fun i => (cellSub i).1
      by_cases hC : p.Lblk ≤ ℓ ∧ x₀ ≠ x_ℓ ∧
          ∀ i, bridgeIsPl midPl i = false →
            paperRefinedCellIsLive p.R0 (cellOf i) ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 (cellOf i)
      · rcases hC with ⟨hL, hx, hLive⟩
        have hℓM : ℓ ≤ p.Mstk := Nat.le_of_lt_succ hℓLt
        have hkN : kF.1 ≤ N := Nat.le_of_lt_succ kF.2
        have hmPos : 0 < 2 * ℓ - 1 := by
          have := p.Lblk_ge_four_div_eps0; rw [certScheduleBaseActual_eps0] at this
          have h1 : (1 : ℝ) ≤ (p.Lblk : ℝ) := le_trans (by unfold certEps0; norm_num) this
          have : 1 ≤ p.Lblk := by exact_mod_cast h1
          omega
        have hmCap : 2 * ℓ - 1 ≤ m_cap := by dsimp only [m_cap]; omega
        have hPsi := bridgeFamily_preExtPsi_le hn8 hRB2Ge1 hL hℓM hcCellPos hTauMstk hConstSmall
          hx midPl cellOf (fun i hi => hQSlRpow (cellOf i) (hLive i hi).1 kF.1 hkN (hLive i hi).2)
        have hThr : ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
              preExtPsi (bridgeFamily hn p.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf)
                (concretePreExtSiteWt hn M_dir RB2 kF.1 c_cell (bridgeIsPl midPl)) ≤
            ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 kF.1 ℓ midPl cellOf := by
          calc _ ≤ ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
                (((n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 kF.1 ℓ midPl cellOf) :=
                mul_le_mul_of_nonneg_left hPsi (by positivity)
            _ = _ := by rw [← mul_assoc, ← Real.rpow_add hnPos]; congr 2; ring
        have hE := hEngN kF.1 hkN (2 * ℓ - 1) hmPos hmCap (bridgeFamily hn p.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf)
          (bridgeIsPl midPl) (fun f hf => (Finset.mem_filter.mp hf).2.1)
          (fun f hf i hi => by
            have hCellF : paperRefinedCellOfPt hn p.R0 M_dir (f i) = cellOf i :=
              (Finset.mem_filter.mp ((Finset.mem_filter.mp hf).2.2.1 i).2.2).2
            rw [hCellF]; exact hLive i hi)
        have hCallMono : (preExtCallCount n L_max (2 * ℓ - 1) : ℝ) ≤ (preExtCallCount n L_max m_cap : ℝ) := by
          exact_mod_cast preExtCallCount_mono hn (by dsimp [L_max]; omega) hmCap
        exact le_trans (le_trans (μ.probOf_mono fun ω h => ⟨h.2.2.2.1, lt_of_le_of_lt hThr h.2.2.2.2⟩) hE)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCallMono (by norm_num)) (by positivity))
      · refine le_trans (le_of_eq ?_) hpUnit0
        unfold FinProbSpace.probOf; refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hC; rfl
    have hCard1 : (Fintype.card Idx1 : ℝ) ≤
        (2 * (n : ℝ) + 1) * ((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) := by
      have hNat : Fintype.card Idx1 ≤ (N + 1) * ((p.Mstk + 1) * n ^ 4 * (2 * C_cell) ^ (2 * p.Mstk)) := by
        dsimp only [Idx1]; rw [Fintype.card_sigma]
        calc ∑ ℓ : Fin (p.Mstk + 1),
                Fintype.card (Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) ×
                  (Fin ℓ.1 → Bool) × (Fin (2 * ℓ.1 - 1) → {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}))
            = ∑ ℓ : Fin (p.Mstk + 1), (N + 1) * n ^ 4 * (2 ^ ℓ.1 * (paperRefinedCellFinset p.R0 M_dir).card ^ (2 * ℓ.1 - 1)) := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; ring
          _ ≤ ∑ _ℓ : Fin (p.Mstk + 1), (N + 1) * n ^ 4 * (2 * C_cell) ^ (2 * p.Mstk) := by
                refine Finset.sum_le_sum fun ℓ _ => Nat.mul_le_mul_left _ ?_
                have h2 : 2 ^ ℓ.1 ≤ 2 ^ (2 * p.Mstk) := Nat.pow_le_pow_right (by decide) (by omega)
                have hC : (paperRefinedCellFinset p.R0 M_dir).card ^ (2 * ℓ.1 - 1) ≤ C_cell ^ (2 * p.Mstk) :=
                  le_trans (Nat.pow_le_pow_left (by dsimp [C_cell]; omega) _)
                    (Nat.pow_le_pow_right (by dsimp [C_cell]; omega) (by omega))
                rw [mul_pow]; exact Nat.mul_le_mul h2 hC
          _ = (p.Mstk + 1) * ((N + 1) * n ^ 4 * (2 * C_cell) ^ (2 * p.Mstk)) := by simp
          _ = (N + 1) * ((p.Mstk + 1) * n ^ 4 * (2 * C_cell) ^ (2 * p.Mstk)) := by ring
      have hCast : (Fintype.card Idx1 : ℝ) ≤
          ((N + 1 : ℕ) : ℝ) * ((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) := by
        exact_mod_cast hNat
      exact le_trans hCast (mul_le_mul_of_nonneg_right hN1 (by positivity))
    calc _ ≤ ∑ _idx : Idx1, pUnit := le_trans (le_trans hCov1 (μ.probOf_exists_univ_le _)) (Finset.sum_le_sum fun idx _ => hEach1 idx)
      _ = (Fintype.card Idx1 : ℝ) * pUnit := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard1 hpUnit0
  -- Bound 2: `ruleExtConeClosing`!
  have hProb2 : μ.probOf (fun ω => prefixStop r2 ω ≤ N ∧ prefixStop r2 ω ≤ prefixStop rStop ω) ≤
      (2 * (n : ℝ) + 1) * (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) * pUnit := by
    let CellSub := {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}
    let Idx2 := Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin 2 → Bool) × CellSub × CellSub
    have hCov2 : μ.probOf (fun ω => prefixStop r2 ω ≤ N ∧ prefixStop r2 ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω => ∃ idx : Idx2,
          let kF := idx.1; let a := idx.2.1; let p₁ := idx.2.2.1; let p₂ := idx.2.2.2.1
          let isPl := idx.2.2.2.2.1; let c₀ := idx.2.2.2.2.2.1.1; let c₁ := idx.2.2.2.2.2.2.1
          p₁ ≠ p₂ ∧ ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) ∧
          (isPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
          (isPl 1 = false → paperRefinedCellIsLive p.R0 c₁ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
          kF.1 ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 kF.1 p₁ p₂ isPl c₀ c₁ <
            ((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂ c₀ c₁) isPl (ω kF)).card : ℝ)) := by
      refine μ.probOf_mono fun ω ⟨hLN, hLLe⟩ => ?_
      rcases (firstFailure_le_iff (fun j => r2 j (pathPrefix ω j))
        ⟨prefixStop r2 ω, Nat.lt_succ_of_le hLN⟩).mp le_rfl with
        ⟨kF, hkLe, a, p₁, p₂, hp, hNC, isPl, c₀, c₁, hc₀, hc₁, hL0, hL1, hGt⟩
      have hPt : pathPrefix ω kF (Fin.last kF.1) = ω kF := by unfold pathPrefix; congr 1
      rw [hPt] at hGt
      exact ⟨(kF, a, p₁, p₂, isPl, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩), hp, hNC, hL0, hL1,
        le_trans (Fin.le_iff_val_le_val.mp hkLe) hLLe, hGt⟩
    have hEach2 : ∀ idx : Idx2, μ.probOf (fun ω =>
          let kF := idx.1; let a := idx.2.1; let p₁ := idx.2.2.1; let p₂ := idx.2.2.2.1
          let isPl := idx.2.2.2.2.1; let c₀ := idx.2.2.2.2.2.1.1; let c₁ := idx.2.2.2.2.2.2.1
          p₁ ≠ p₂ ∧ ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) ∧
          (isPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
          (isPl 1 = false → paperRefinedCellIsLive p.R0 c₁ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
          kF.1 ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 kF.1 p₁ p₂ isPl c₀ c₁ <
            ((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂ c₀ c₁) isPl (ω kF)).card : ℝ)) ≤ pUnit := by
      rintro ⟨kF, a, p₁, p₂, isPl, ⟨c₀, _⟩, ⟨c₁, _⟩⟩
      by_cases hC : p₁ ≠ p₂ ∧ ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) ∧
          (isPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
          (isPl 1 = false → paperRefinedCellIsLive p.R0 c₁ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₁)
      · rcases hC with ⟨hp, hNC, hL0, hL1⟩
        have hkN : kF.1 ≤ N := Nat.le_of_lt_succ kF.2
        have hPsi := coneClosingFamily_preExtPsi_le (M_dir := M_dir) (k := kF.1) hn8 hRB2Ge1 hcCellPos hSmallCone hp hNC isPl c₀ c₁
        have hThr : ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
              preExtPsi (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂ c₀ c₁)
                (concretePreExtSiteWt hn M_dir RB2 kF.1 c_cell isPl) ≤
            ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 kF.1 p₁ p₂ isPl c₀ c₁ := by
          calc _ ≤ ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
                (((n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 kF.1 p₁ p₂ isPl c₀ c₁) :=
                mul_le_mul_of_nonneg_left hPsi (by positivity)
            _ = _ := by rw [← mul_assoc, ← Real.rpow_add hnPos]; congr 2; ring
        have hE := hEngN kF.1 hkN 2 (by decide) (by dsimp [m_cap]; omega)
          (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂ c₀ c₁) isPl (fun f hf => (Finset.mem_filter.mp hf).2.1)
          (fun f hf i hi => by
            have hGf := (Finset.mem_filter.mp hf).2
            fin_cases i
            · change paperRefinedCellIsLive p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 0)) ∧
                kF.1 ≤ paperRefinedCellExitTick n p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 0))
              rw [(Finset.mem_filter.mp hGf.2.2.2.2.1).2]; exact hL0 hi
            · change paperRefinedCellIsLive p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 1)) ∧
                kF.1 ≤ paperRefinedCellExitTick n p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 1))
              rw [(Finset.mem_filter.mp hGf.2.2.2.2.2.1).2]; exact hL1 hi)
        have hCallMono : (preExtCallCount n L_max 2 : ℝ) ≤ (preExtCallCount n L_max m_cap : ℝ) := by
          exact_mod_cast preExtCallCount_mono hn (by dsimp [L_max]; omega) (by dsimp [m_cap]; omega)
        exact le_trans (le_trans (μ.probOf_mono fun ω h => ⟨h.2.2.2.2.1, lt_of_le_of_lt hThr h.2.2.2.2.2⟩) hE)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCallMono (by norm_num)) (by positivity))
      · refine le_trans (le_of_eq ?_) hpUnit0
        unfold FinProbSpace.probOf; refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h; exact absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hC; rfl
    have hCard2 : (Fintype.card Idx2 : ℝ) ≤ (2 * (n : ℝ) + 1) * (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) := by
      have hNat : Fintype.card Idx2 ≤ (N + 1) * (n ^ 6 * 4 * C_cell ^ 2) := by
        dsimp only [Idx2, CellSub]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        have hC : (paperRefinedCellFinset p.R0 M_dir).card ≤ C_cell := by dsimp [C_cell]; omega
        have hSq := Nat.mul_le_mul hC hC
        have hL : (N + 1) * ((n * n) * ((n * n) * ((n * n) * (2 ^ 2 * ((paperRefinedCellFinset p.R0 M_dir).card * (paperRefinedCellFinset p.R0 M_dir).card))))) =
            (N + 1) * (n ^ 6 * 4 * ((paperRefinedCellFinset p.R0 M_dir).card * (paperRefinedCellFinset p.R0 M_dir).card)) := by ring
        have hR : (N + 1) * (n ^ 6 * 4 * C_cell ^ 2) = (N + 1) * (n ^ 6 * 4 * (C_cell * C_cell)) := by ring
        rw [hL, hR]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSq)
      have hCast : (Fintype.card Idx2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) := by exact_mod_cast hNat
      exact le_trans hCast (mul_le_mul_of_nonneg_right hN1 (by positivity))
    calc _ ≤ ∑ _idx : Idx2, pUnit := le_trans (le_trans hCov2 (μ.probOf_exists_univ_le _)) (Finset.sum_le_sum fun idx _ => hEach2 idx)
      _ = (Fintype.card Idx2 : ℝ) * pUnit := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard2 hpUnit0
  -- Bound 3: `ruleExtFourCycleBridge`!
  have hProb3 : μ.probOf (fun ω => prefixStop r3 ω ≤ N ∧ prefixStop r3 ω ≤ prefixStop rStop ω) ≤
      (2 * (n : ℝ) + 1) * (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3) * pUnit := by
    let CellSub := {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}
    let Idx3 := Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin 2 → Bool) × CellSub × CellSub × CellSub
    have hCov3 : μ.probOf (fun ω => prefixStop r3 ω ≤ N ∧ prefixStop r3 ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω => ∃ idx : Idx3,
          let kF := idx.1; let a := idx.2.1; let b := idx.2.2.1; let midPl := idx.2.2.2.1
          let c₀ := idx.2.2.2.2.1.1; let c₁ := idx.2.2.2.2.2.1.1; let c₂ := idx.2.2.2.2.2.2.1
          a ≠ b ∧
          (midPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
          (paperRefinedCellIsLive p.R0 c₁ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
          (midPl 1 = false → paperRefinedCellIsLive p.R0 c₂ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₂) ∧
          kF.1 ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 kF.1 midPl c₀ c₁ c₂ <
            ((preExtRealized (fourCycleBridgeFamily hn p.R0 M_dir RB2 a b c₀ c₁ c₂)
              (fourCycleIsPl midPl) (ω kF)).card : ℝ)) := by
      refine μ.probOf_mono fun ω ⟨hLN, hLLe⟩ => ?_
      rcases (firstFailure_le_iff (fun j => r3 j (pathPrefix ω j))
        ⟨prefixStop r3 ω, Nat.lt_succ_of_le hLN⟩).mp le_rfl with
        ⟨kF, hkLe, a, b, hab, midPl, c₀, c₁, c₂, hc₀, hc₁, hc₂, hL0, hL1, hL2, hGt⟩
      have hPt : pathPrefix ω kF (Fin.last kF.1) = ω kF := by unfold pathPrefix; congr 1
      rw [hPt] at hGt
      exact ⟨(kF, a, b, midPl, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩), hab, hL0, hL1, hL2,
        le_trans (Fin.le_iff_val_le_val.mp hkLe) hLLe, hGt⟩
    have hEach3 : ∀ idx : Idx3, μ.probOf (fun ω =>
          let kF := idx.1; let a := idx.2.1; let b := idx.2.2.1; let midPl := idx.2.2.2.1
          let c₀ := idx.2.2.2.2.1.1; let c₁ := idx.2.2.2.2.2.1.1; let c₂ := idx.2.2.2.2.2.2.1
          a ≠ b ∧
          (midPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
          (paperRefinedCellIsLive p.R0 c₁ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
          (midPl 1 = false → paperRefinedCellIsLive p.R0 c₂ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₂) ∧
          kF.1 ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 kF.1 midPl c₀ c₁ c₂ <
            ((preExtRealized (fourCycleBridgeFamily hn p.R0 M_dir RB2 a b c₀ c₁ c₂)
              (fourCycleIsPl midPl) (ω kF)).card : ℝ)) ≤ pUnit := by
      rintro ⟨kF, a, b, midPl, ⟨c₀, _⟩, ⟨c₁, _⟩, ⟨c₂, _⟩⟩
      by_cases hC : a ≠ b ∧
          (midPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₀) ∧
          (paperRefinedCellIsLive p.R0 c₁ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₁) ∧
          (midPl 1 = false → paperRefinedCellIsLive p.R0 c₂ ∧ kF.1 ≤ paperRefinedCellExitTick n p.R0 c₂)
      · rcases hC with ⟨hab, hL0, hL1, hL2⟩
        have hkN : kF.1 ≤ N := Nat.le_of_lt_succ kF.2
        have hPsi := fourCycleBridgeFamily_preExtPsi_le (M_dir := M_dir) (k := kF.1) hn8 hRB2Ge1 hcCellPos hSmall4c hab midPl c₀ c₁ c₂
        have hThr : ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
              preExtPsi (fourCycleBridgeFamily hn p.R0 M_dir RB2 a b c₀ c₁ c₂)
                (concretePreExtSiteWt hn M_dir RB2 kF.1 c_cell (fourCycleIsPl midPl)) ≤
            ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 kF.1 midPl c₀ c₁ c₂ := by
          calc _ ≤ ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) *
                (((n : ℝ) ^ ((4 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 kF.1 midPl c₀ c₁ c₂) :=
                mul_le_mul_of_nonneg_left hPsi (by positivity)
            _ = _ := by rw [← mul_assoc, ← Real.rpow_add hnPos]; congr 2; ring
        have hE := hEngN kF.1 hkN 3 (by decide) (by dsimp [m_cap]; omega)
          (fourCycleBridgeFamily hn p.R0 M_dir RB2 a b c₀ c₁ c₂) (fourCycleIsPl midPl)
          (fun f hf => (Finset.mem_filter.mp hf).2.1)
          (fun f hf i hi => by
            have hGf := (Finset.mem_filter.mp hf).2
            fin_cases i
            · change paperRefinedCellIsLive p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 0)) ∧
                kF.1 ≤ paperRefinedCellExitTick n p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 0))
              rw [(Finset.mem_filter.mp hGf.2.2.2.2.2.1).2]; exact hL0 hi
            · change paperRefinedCellIsLive p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 1)) ∧
                kF.1 ≤ paperRefinedCellExitTick n p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 1))
              rw [(Finset.mem_filter.mp hGf.2.2.2.2.2.2.1).2]; exact hL1
            · change paperRefinedCellIsLive p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 2)) ∧
                kF.1 ≤ paperRefinedCellExitTick n p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f 2))
              rw [(Finset.mem_filter.mp hGf.2.2.2.2.2.2.2.1).2]; exact hL2 hi)
        have hCallMono : (preExtCallCount n L_max 3 : ℝ) ≤ (preExtCallCount n L_max m_cap : ℝ) := by
          exact_mod_cast preExtCallCount_mono hn (by dsimp [L_max]; omega) (by dsimp [m_cap]; omega)
        exact le_trans (le_trans (μ.probOf_mono fun ω h => ⟨h.2.2.2.2.1, lt_of_le_of_lt hThr h.2.2.2.2.2⟩) hE)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCallMono (by norm_num)) (by positivity))
      · refine le_trans (le_of_eq ?_) hpUnit0
        unfold FinProbSpace.probOf; refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h; exact absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hC; rfl
    have hCard3 : (Fintype.card Idx3 : ℝ) ≤ (2 * (n : ℝ) + 1) * (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3) := by
      have hNat : Fintype.card Idx3 ≤ (N + 1) * (n ^ 4 * 4 * C_cell ^ 3) := by
        dsimp only [Idx3, CellSub]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        have hC : (paperRefinedCellFinset p.R0 M_dir).card ≤ C_cell := by dsimp [C_cell]; omega
        have hCu := Nat.mul_le_mul hC (Nat.mul_le_mul hC hC)
        have hL : (N + 1) * ((n * n) * ((n * n) * (2 ^ 2 * ((paperRefinedCellFinset p.R0 M_dir).card * ((paperRefinedCellFinset p.R0 M_dir).card * (paperRefinedCellFinset p.R0 M_dir).card))))) =
            (N + 1) * (n ^ 4 * 4 * ((paperRefinedCellFinset p.R0 M_dir).card * ((paperRefinedCellFinset p.R0 M_dir).card * (paperRefinedCellFinset p.R0 M_dir).card))) := by ring
        have hR : (N + 1) * (n ^ 4 * 4 * C_cell ^ 3) = (N + 1) * (n ^ 4 * 4 * (C_cell * (C_cell * C_cell))) := by ring
        rw [hL, hR]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCu)
      have hCast : (Fintype.card Idx3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3) := by exact_mod_cast hNat
      exact le_trans hCast (mul_le_mul_of_nonneg_right hN1 (by positivity))
    calc _ ≤ ∑ _idx : Idx3, pUnit := le_trans (le_trans hCov3 (μ.probOf_exists_univ_le _)) (Finset.sum_le_sum fun idx _ => hEach3 idx)
      _ = (Fintype.card Idx3 : ℝ) * pUnit := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard3 hpUnit0
  -- Sum the 3 bounds into `extPreExtActualTailBound M_dir n`!
  unfold extPreExtActualTailBound
  have hSumEq :
      (2 * (n : ℝ) + 1) * ((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) * pUnit +
      (2 * (n : ℝ) + 1) * (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) * pUnit +
      (2 * (n : ℝ) + 1) * (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3) * pUnit =
      ((2 * (n : ℝ) + 1) *
        (((p.Mstk + 1 : ℝ) * ((n : ℝ) ^ 4) * ((2 * C_cell : ℕ) : ℝ) ^ (2 * p.Mstk)) +
         (((n : ℝ) ^ 6) * 4 * (C_cell : ℝ) ^ 2) +
         (((n : ℝ) ^ 4) * 4 * (C_cell : ℝ) ^ 3))) * pUnit := by ring
  linarith only [hSplit3, hProb1, hProb2, hProb3, hSumEq]

end NoThreeInLine.Closure
