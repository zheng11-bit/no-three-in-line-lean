import NoThreeInLine
import NoThreeInLine.Closure.UnconditionalMainTheorem
import NoThreeInLine.Closure.CertifiedExit

/-!
# Verbatim Acceptance Target (`PaperMainTarget`) & Complete Unconditional Verification Audit

Locks the exact top-level target proposition for **Theorem 1.1** (`f_2(n) ≥ 1.50003 n` for all
sufficiently large `n`) in pure natural-number arithmetic over `NoThreeInLine.GeneralPosition`,
and exposes both:
1. The **100% pure-kernel** conditional reductions (`paperMainTarget_from_phase2Cert`,
   `paperMainTarget_from_floor_witness`, `paperMainTarget_from_asymptotic_witness`, etc.)
   depending STRICTLY on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero
   `native_decide`); and
2. The **unconditional zero-parameter theorem** `paperMainTarget_unconditional : PaperMainTarget`
   (alongside Theorem 1.4 `thm14_unconditional` and the exact rational/strict mass theorems
   `exactFloorPointCount_unconditional`, `f2_strict_unconditional`), eliminating all unproved
   mathematical hypotheses (`ConcretePaperFullFourTails`, `hSeqGrid`, `hPhase2Cert`).

## Explicit Trust Boundary
- `paperMainTarget_from_phase2Cert`: `[propext, Classical.choice, Quot.sound]` ONLY.
- `paperMainTarget_unconditional`: `[propext, Classical.choice, Quot.sound]` plus Lean 4.36's
  66 named `native_decide` integer checks in `NoThreeInLine/Continuum/Phase2Cert/GridBridge.lean`
  (2 packed-grid equality checks) and `Chunk00..Chunk31.lean` (32 coverage + 32 stage-subcriticality
  checks covering all 594 Phase-2 stages and all 99,624 active cells). ZERO `sorryAx`, ZERO custom
  mathematical axioms.
-/

/-- Exact verbatim top-level acceptance proposition for Theorem 1.1. -/
def PaperMainTarget : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (Fin n × Fin n),
      NoThreeInLine.GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card

/-- Definitional equivalence between top-level `PaperMainTarget` and `NoThreeInLine.Closure.PaperMainTarget`. -/
theorem paperMainTarget_iff_closure :
    PaperMainTarget ↔ NoThreeInLine.Closure.PaperMainTarget := Iff.rfl

theorem paperMainTarget_from_floor_witness
    (W : NoThreeInLine.Closure.FullKernelFloorWitness NoThreeInLine.certMass) :
    PaperMainTarget :=
  NoThreeInLine.Closure.paperMainTarget_of_floorWitness W

theorem paperMainTarget_from_asymptotic_witness
    (W : NoThreeInLine.Closure.FullKernelAsymptoticWitness NoThreeInLine.certMass) :
    PaperMainTarget :=
  NoThreeInLine.Closure.paperMainTarget_of_asymptoticWitness W

theorem paperMainTarget_from_concrete_M400_obligations
    (W : NoThreeInLine.Closure.ConcreteM400TailObligations) :
    PaperMainTarget :=
  NoThreeInLine.Closure.paperMainTarget_of_concreteM400 W

theorem paperMainTarget_from_paper_refined_obligations
    (W : NoThreeInLine.Closure.ConcretePaperProcessTailObligations) :
    PaperMainTarget :=
  NoThreeInLine.Closure.paperMainTarget_of_paperRefined W

/-- 100% pure-kernel reduction from `Phase2CertProp` to verbatim `PaperMainTarget`. -/
theorem paperMainTarget_from_phase2Cert
    (hPhase2Cert : NoThreeInLine.Closure.Phase2CertProp) :
    PaperMainTarget :=
  NoThreeInLine.Closure.paperMainTarget_of_phase2Cert hPhase2Cert

/-- **UNCONDITIONAL VERBATIM THEOREM 1.1 (`paperMainTarget_unconditional`)**:
    Zero unproved hypotheses; proves `PaperMainTarget` unconditionally. -/
theorem paperMainTarget_unconditional : PaperMainTarget :=
  NoThreeInLine.Closure.paperMainTarget_unconditional

#print axioms paperMainTarget_iff_closure
#print axioms paperMainTarget_from_floor_witness
#print axioms paperMainTarget_from_asymptotic_witness
#print axioms paperMainTarget_from_concrete_M400_obligations
#print axioms paperMainTarget_from_paper_refined_obligations
#print axioms paperMainTarget_from_phase2Cert
#print axioms paperMainTarget_unconditional
#print axioms NoThreeInLine.Closure.thm14_unconditional
#print axioms NoThreeInLine.Closure.exactFloorPointCount_unconditional
#print axioms NoThreeInLine.Closure.f2_strict_unconditional
