import NoThreeInLine.Closure.ConcreteFourTailsAssembly
import NoThreeInLine.Closure.ExactFloorBound
import NoThreeInLine.Continuum.Phase2Cert

/-!
# Unconditional Formal Proof of Theorem 1.1 (`PaperMainTarget`) & Theorem 1.4 (`UnconditionalMainTheorem`)

Combines:
1. The **100% pure-kernel** four-tails assembly (`ConcreteFourTailsAssembly.paperMainTarget_of_phase2Cert`,
   axioms `[propext, Classical.choice, Quot.sound]` ONLY), and
2. The complete 594-stage Phase-2 continuum subcriticality certificate across all 99,624 active cells
   (`Continuum.phase2Cert_proved`, using the `QuadtreeFast` soundness bridge and
   `native_decide` over `Phase2Cert/GridBridge` and `Phase2Cert/Chunk00..Chunk31`)

to establish **unconditionally** (ZERO unproved hypotheses, ZERO `sorry`, ZERO `admit`, ZERO custom axioms):
- `concretePaperFullFourTails_unconditional : ConcretePaperFullFourTails`
- `thm14_unconditional` (Theorem 1.4: `1 - o(1)` completion probability of the three-band lattice process)
- `paperMainTarget_unconditional : PaperMainTarget` (verbatim Theorem 1.1: `f_2(n) ≥ 1.50003 n` for all
  sufficiently large `n`)!

## Explicit Trust Boundary
- `#print axioms NoThreeInLine.Closure.paperMainTarget_of_phase2Cert` = `[propext, Classical.choice, Quot.sound]`
- The unconditional declarations additionally use Lean 4.36's 66 named `native_decide` integer checks
  (`certStageArr_eq`, `certValArr_eq`, and `chunk00..chunk31_{cover,stages}_ok` across 594 stages,
  99,624 active cells, 573,360 quadtree leaves, and 181,421,616 slope bins). `scripts/colab_axiom_audit.lean`
  and `scripts/colab_audit.sh` enforce exact set equality against these 66 names.
-/

namespace NoThreeInLine.Closure

open Classical NoThreeInLine.Process

/-- Discharges `Phase2CertProp` directly from `Continuum.phase2Cert_proved` (definitional match!). -/
theorem phase2CertProp_proved : Phase2CertProp :=
  NoThreeInLine.Continuum.phase2Cert_proved

/-- Complete unconditional inhabitant of `ConcretePaperFullFourTails`. -/
noncomputable def concretePaperFullFourTails_unconditional : ConcretePaperFullFourTails :=
  concretePaperFullFourTails_of_phase2Cert phase2CertProp_proved

/-- **UNCONDITIONAL THEOREM 1.4 (`thm14_unconditional`)**:
    For every `ε > 0` and all sufficiently large `n`, the concrete Section 4.1–4.3 three-band
    lattice process `fullThreeBandKernel (concretePaperSpecFull ...)` completes all `⌊certMass * n⌋`
    steps without aborting with probability `> 1 - ε`! -/
theorem thm14_unconditional :
    let W := concretePaperFullFourTails_unconditional
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n W.R0)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) :=
  thm14_prob_one_of_phase2Cert phase2CertProp_proved

/-- **UNCONDITIONAL VERBATIM THEOREM 1.1 (`paperMainTarget_unconditional`)**:
    For all sufficiently large `n`, there exists `S : Finset (Fin n × Fin n)` in general position
    (`NoThreeInLine.GeneralPosition S`) satisfying `150003 * n ≤ 100000 * S.card`! -/
theorem paperMainTarget_unconditional : PaperMainTarget :=
  paperMainTarget_of_phase2Cert phase2CertProp_proved

/-- Keep the integer rounding and the full rational mass visible. -/
theorem exactFloorPointCount_unconditional :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset (Fin n × Fin n),
      GeneralPosition S ∧ S.card =
        Nat.floor ((4800096573089 / 3200000000000 : ℝ) * (n : ℝ)) :=
  exactFloorPointCount_of_fourTails concretePaperFullFourTails_unconditional

theorem f2_gt_coeff_unconditional :
    ∀ c : ℝ, c < 4800096573089 / 3200000000000 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (n : ℝ) < (f2 n : ℝ) :=
  f2_gt_coeff_of_fourTails concretePaperFullFourTails_unconditional

/-- The strict decimal lower bound from the second display in Theorem 1.1. -/
theorem f2_strict_unconditional :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 150003017 * n < 100000000 * f2 n :=
  f2_strict_of_fourTails concretePaperFullFourTails_unconditional

end NoThreeInLine.Closure
