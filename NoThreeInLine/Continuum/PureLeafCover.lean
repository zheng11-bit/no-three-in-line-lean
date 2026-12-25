import NoThreeInLine.Continuum.QuadtreeBridge

/-!
# Sound Pure-Kernel Quadtree Leaf Cover Combinators (`PureLeafCover`)

Ported from independently verified `M400LeafProofProbe.lean` (exit 0, standard axioms only).
Provides sound kernel combinators for assembling full multi-stage, multi-leaf quadtree
subcriticality certificates from separately checked line-sum upper bounds (`alphaUpper_from_lineUpper`)
and separately checked leaf arithmetic (`CheckedQuad.sound`), keeping untrusted external witness
tables strictly separated from kernel-verified soundness!
-/

namespace NoThreeInLine.Continuum

open NoThreeInLineCert
open scoped BigOperators

lemma ceilDiv_le_ceilDiv {x y d : ℕ} (h : x ≤ y) :
    ceilDiv x d ≤ ceilDiv y d := by
  unfold ceilDiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h d) 1)

/-- Upper numerator for one direction (`H` or `V`), given a table of upper bounds on line sums. -/
def directionUpper (M B q nS : ℕ) (lineUpper : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.range nS,
    let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let den := M * B * (2 * q * sm.natAbs)
    let bound := ceilDiv (lineUpper m * qScale) den
    bound * bound

/-- Sound assembly of `pureSubcellSupAlpha` from per-slope line-sum upper bounds (`H` and `V`). -/
theorem alphaUpper_from_lineUpper
    (grid gridT : Array ℕ) (M B q nS a b : ℕ) (horizontal vertical : ℕ → ℕ)
    (hHorizontal : ∀ m < nS, pureLineSumH grid M q nS a b m ≤ horizontal m)
    (hVertical : ∀ m < nS, pureLineSumH gridT M q nS b a m ≤ vertical m) :
    pureSubcellSupAlpha grid gridT M B q nS a b ≤
      directionUpper M B q nS horizontal + directionUpper M B q nS vertical := by
  unfold pureSubcellSupAlpha directionUpper
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro m hm
    dsimp only
    let den := M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)
    have h : ceilDiv (pureLineSumH grid M q nS a b m * qScale) den ≤
        ceilDiv (horizontal m * qScale) den :=
      ceilDiv_le_ceilDiv (Nat.mul_le_mul_right _ (hHorizontal m (Finset.mem_range.mp hm)))
    exact Nat.mul_le_mul h h
  · apply Finset.sum_le_sum
    intro m hm
    dsimp only
    let den := M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)
    have h : ceilDiv (pureLineSumH gridT M q nS b a m * qScale) den ≤
        ceilDiv (vertical m * qScale) den :=
      ceilDiv_le_ceilDiv (Nat.mul_le_mul_right _ (hVertical m (Finset.mem_range.mp hm)))
    exact Nat.mul_le_mul h h

/-- Inductive pure-kernel certificate tree for quadtree subcriticality (`CheckedQuad`). -/
inductive CheckedQuad (grid gridT : Array ℕ) (M B : ℕ) : ℕ → ℕ → ℕ → QuadCert → Prop where
  | leaf {q a b nS cap : ℕ} (positive : 0 < nS) (even : nS % 2 = 0)
      (upper : pureSubcellSupAlpha grid gridT M B q nS a b ≤ cap)
      (strict : checkAlphaStrictLT1 cap nS = true) :
      CheckedQuad grid gridT M B q a b (.leaf nS)
  | split {q a b : ℕ} {c00 c01 c10 c11 : QuadCert}
      (h00 : CheckedQuad grid gridT M B (2 * q) (2 * a) (2 * b) c00)
      (h01 : CheckedQuad grid gridT M B (2 * q) (2 * a) (2 * b + 1) c01)
      (h10 : CheckedQuad grid gridT M B (2 * q) (2 * a + 1) (2 * b) c10)
      (h11 : CheckedQuad grid gridT M B (2 * q) (2 * a + 1) (2 * b + 1) c11) :
      CheckedQuad grid gridT M B q a b (.split c00 c01 c10 c11)

/-- Soundness of `CheckedQuad`: any kernel-verified `CheckedQuad` tree implies `pureCheckQuadCert = true`! -/
theorem CheckedQuad.sound {grid gridT : Array ℕ} {M B q a b : ℕ} {cert : QuadCert}
    (h : CheckedQuad grid gridT M B q a b cert) :
    pureCheckQuadCert grid gridT M B q a b cert = true := by
  induction h with
  | leaf positive even upper strict =>
    simp only [pureCheckQuadCert, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨positive, even⟩, ?_⟩
    unfold checkAlphaStrictLT1 at strict ⊢
    exact decide_eq_true (lt_of_le_of_lt (Nat.mul_le_mul_left _ upper) (of_decide_eq_true strict))
  | split _ _ _ _ h00 h01 h10 h11 =>
    simp only [pureCheckQuadCert, h00, h01, h10, h11, Bool.and_self]

end NoThreeInLine.Continuum
