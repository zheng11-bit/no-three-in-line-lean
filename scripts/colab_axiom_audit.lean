import Lean.Util.CollectAxioms
import Lean.Util.Sorry
import Lean.PrivateName
import NoThreeInLine.VerificationTarget

/-!
# Strict In-Kernel Independent Axiom & Semantic Alignment Audit

Independently restates `Collinear`, `GeneralPosition`, `f2`, and `PaperMainTarget`, checks
definitional alignment (`Iff.rfl` / `rfl`) with the project's top-level unconditional theorems,
verifies all 66 Phase-2 `native_decide` check equations, prints `#print axioms` for 34 targets
(10 closed unconditional results + 24 pure-kernel reductions/bridges), and runs an in-kernel
`Lean.collectAxioms` / `hasSorry` / exact set-equality / 516-module axiom inventory check.

Trust boundary:
- All 24 pure-kernel reductions/bridges: strictly subset of `[propext, Classical.choice, Quot.sound]`.
- All 10 closed unconditional targets: EXACTLY `[propext, Classical.choice, Quot.sound]` plus the
  66 named Lean 4.36 `native_decide` integer checks in `Phase2Cert/GridBridge.lean` (2) and
  `Phase2Cert/Chunk00..Chunk31.lean` (64).
- Zero `sorry`, zero `admit`, zero custom mathematical axioms anywhere in the 516 imported project
  modules.
-/

namespace ColabIndependentAudit

def detZero (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

def point {n : ℕ} (p : Fin n × Fin n) : ℤ × ℤ :=
  ((p.1.val : ℤ), (p.2.val : ℤ))

def good {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    p ≠ q → q ≠ r → p ≠ r → ¬ detZero (point p) (point q) (point r)

def goal : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (Fin n × Fin n), good S ∧ 150003 * n ≤ 100000 * S.card

example (p q r : ℤ × ℤ) : NoThreeInLine.Collinear p q r ↔ detZero p q r := Iff.rfl
example {n : ℕ} (S : Finset (Fin n × Fin n)) :
    NoThreeInLine.GeneralPosition S ↔ good S := Iff.rfl
example (n : ℕ) : NoThreeInLine.f2 n =
    sSup { k : ℕ | ∃ S : Finset (Fin n × Fin n), good S ∧ S.card = k } := rfl
example : PaperMainTarget ↔ goal := Iff.rfl
example : NoThreeInLine.Closure.PaperMainTarget ↔ goal := Iff.rfl
example : goal := _root_.paperMainTarget_unconditional
example : goal := NoThreeInLine.Closure.paperMainTarget_unconditional
example : NoThreeInLine.Closure.Phase2CertProp → goal :=
  _root_.paperMainTarget_from_phase2Cert
example : NoThreeInLine.Closure.Phase2CertProp :=
  NoThreeInLine.Continuum.phase2Cert_proved
example : NoThreeInLine.certMass = (4800096573089 / 3200000000000 : ℝ) := rfl
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset (Fin n × Fin n),
    good S ∧ S.card = Nat.floor ((4800096573089 / 3200000000000 : ℝ) * (n : ℝ)) :=
  NoThreeInLine.Closure.exactFloorPointCount_unconditional
example : ∀ c : ℝ, c < 4800096573089 / 3200000000000 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (n : ℝ) < (NoThreeInLine.f2 n : ℝ) :=
  NoThreeInLine.Closure.f2_gt_coeff_unconditional
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 150003017 * n < 100000000 * NoThreeInLine.f2 n :=
  NoThreeInLine.Closure.f2_strict_unconditional

section
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Closure
example :
    let W := concretePaperFullFourTails_unconditional
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (hn : 0 < n),
      let N := Nat.floor ((4800096573089 / 3200000000000 : ℝ) * (n : ℝ))
      let spec := concretePaperSpecFull hn W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec)
        (initFullState n (PaperBand1LineIdx n W.R0)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) :=
  NoThreeInLine.Closure.thm14_unconditional
end

end ColabIndependentAudit

section
open NoThreeInLine.Continuum NoThreeInLine.Continuum.Phase2Cert
open NoThreeInLine.Continuum.QuadtreeFastKernel

example : certStageArr = gridTreeToArray 400 certStageGrid := certStageArr_eq
example : certValArr = gridTreeToArray 400 certValGrid := certValArr_eq

example : fastCheckRangeCoverArr certStageArr 0 31 planChunk00 = true := chunk00_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 0 31 planChunk00 = true := chunk00_stages_ok
example : fastCheckRangeCoverArr certStageArr 31 71 planChunk01 = true := chunk01_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 31 71 planChunk01 = true := chunk01_stages_ok
example : fastCheckRangeCoverArr certStageArr 71 125 planChunk02 = true := chunk02_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 71 125 planChunk02 = true := chunk02_stages_ok
example : fastCheckRangeCoverArr certStageArr 125 171 planChunk03 = true := chunk03_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 125 171 planChunk03 = true := chunk03_stages_ok
example : fastCheckRangeCoverArr certStageArr 171 215 planChunk04 = true := chunk04_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 171 215 planChunk04 = true := chunk04_stages_ok
example : fastCheckRangeCoverArr certStageArr 215 261 planChunk05 = true := chunk05_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 215 261 planChunk05 = true := chunk05_stages_ok
example : fastCheckRangeCoverArr certStageArr 261 291 planChunk06 = true := chunk06_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 261 291 planChunk06 = true := chunk06_stages_ok
example : fastCheckRangeCoverArr certStageArr 291 314 planChunk07 = true := chunk07_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 291 314 planChunk07 = true := chunk07_stages_ok
example : fastCheckRangeCoverArr certStageArr 314 329 planChunk08 = true := chunk08_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 314 329 planChunk08 = true := chunk08_stages_ok
example : fastCheckRangeCoverArr certStageArr 329 343 planChunk09 = true := chunk09_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 329 343 planChunk09 = true := chunk09_stages_ok
example : fastCheckRangeCoverArr certStageArr 343 356 planChunk10 = true := chunk10_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 343 356 planChunk10 = true := chunk10_stages_ok
example : fastCheckRangeCoverArr certStageArr 356 371 planChunk11 = true := chunk11_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 356 371 planChunk11 = true := chunk11_stages_ok
example : fastCheckRangeCoverArr certStageArr 371 383 planChunk12 = true := chunk12_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 371 383 planChunk12 = true := chunk12_stages_ok
example : fastCheckRangeCoverArr certStageArr 383 409 planChunk13 = true := chunk13_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 383 409 planChunk13 = true := chunk13_stages_ok
example : fastCheckRangeCoverArr certStageArr 409 431 planChunk14 = true := chunk14_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 409 431 planChunk14 = true := chunk14_stages_ok
example : fastCheckRangeCoverArr certStageArr 431 450 planChunk15 = true := chunk15_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 431 450 planChunk15 = true := chunk15_stages_ok
example : fastCheckRangeCoverArr certStageArr 450 468 planChunk16 = true := chunk16_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 450 468 planChunk16 = true := chunk16_stages_ok
example : fastCheckRangeCoverArr certStageArr 468 485 planChunk17 = true := chunk17_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 468 485 planChunk17 = true := chunk17_stages_ok
example : fastCheckRangeCoverArr certStageArr 485 500 planChunk18 = true := chunk18_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 485 500 planChunk18 = true := chunk18_stages_ok
example : fastCheckRangeCoverArr certStageArr 500 513 planChunk19 = true := chunk19_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 500 513 planChunk19 = true := chunk19_stages_ok
example : fastCheckRangeCoverArr certStageArr 513 526 planChunk20 = true := chunk20_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 513 526 planChunk20 = true := chunk20_stages_ok
example : fastCheckRangeCoverArr certStageArr 526 537 planChunk21 = true := chunk21_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 526 537 planChunk21 = true := chunk21_stages_ok
example : fastCheckRangeCoverArr certStageArr 537 547 planChunk22 = true := chunk22_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 537 547 planChunk22 = true := chunk22_stages_ok
example : fastCheckRangeCoverArr certStageArr 547 556 planChunk23 = true := chunk23_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 547 556 planChunk23 = true := chunk23_stages_ok
example : fastCheckRangeCoverArr certStageArr 556 564 planChunk24 = true := chunk24_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 556 564 planChunk24 = true := chunk24_stages_ok
example : fastCheckRangeCoverArr certStageArr 564 572 planChunk25 = true := chunk25_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 564 572 planChunk25 = true := chunk25_stages_ok
example : fastCheckRangeCoverArr certStageArr 572 578 planChunk26 = true := chunk26_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 572 578 planChunk26 = true := chunk26_stages_ok
example : fastCheckRangeCoverArr certStageArr 578 583 planChunk27 = true := chunk27_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 578 583 planChunk27 = true := chunk27_stages_ok
example : fastCheckRangeCoverArr certStageArr 583 588 planChunk28 = true := chunk28_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 583 588 planChunk28 = true := chunk28_stages_ok
example : fastCheckRangeCoverArr certStageArr 588 591 planChunk29 = true := chunk29_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 588 591 planChunk29 = true := chunk29_stages_ok
example : fastCheckRangeCoverArr certStageArr 591 593 planChunk30 = true := chunk30_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 591 593 planChunk30 = true := chunk30_stages_ok
example : fastCheckRangeCoverArr certStageArr 593 594 planChunk31 = true := chunk31_cover_ok
example : fastCheckStageRangeArr certStageArr certValArr 593 594 planChunk31 = true := chunk31_stages_ok
end

-- 10 closed unconditional targets (MUST equal EXACTLY 3 standard + 66 Phase-2 native_decide checks):
#print axioms paperMainTarget_unconditional
#print axioms NoThreeInLine.Closure.paperMainTarget_unconditional
#print axioms NoThreeInLine.Closure.phase2CertProp_proved
#print axioms NoThreeInLine.Continuum.phase2Cert_proved
#print axioms NoThreeInLine.Closure.concretePaperFullFourTails_unconditional
#print axioms NoThreeInLine.Closure.thm14_unconditional
#print axioms NoThreeInLine.Closure.exactFloorPointCount_unconditional
#print axioms NoThreeInLine.Closure.f2_gt_coeff_unconditional
#print axioms NoThreeInLine.Closure.f2_strict_unconditional
#print axioms NoThreeInLine.Closure.sharp_qSl_exit_unconditional

-- 24 pure-kernel reductions & soundness bridges (MUST be subset of [propext, Classical.choice, Quot.sound]):
#print axioms paperMainTarget_from_phase2Cert
#print axioms NoThreeInLine.Closure.concretePaperFullFourTails_of_phase2Cert
#print axioms NoThreeInLine.Closure.thm14_prob_one_of_phase2Cert
#print axioms NoThreeInLine.Closure.paperMainTarget_of_phase2Cert
#print axioms NoThreeInLine.Closure.concretePaperSpecFull_paperMainTarget
#print axioms NoThreeInLine.Closure.concretePaperSpecFull_thm14_prob_one
#print axioms NoThreeInLine.Closure.concretePaperSpecFull_prob_abort_le_four_paper_tails
#print axioms NoThreeInLine.Closure.stkRes_weighted_late_lo_discharge
#print axioms NoThreeInLine.Closure.stkRes_weighted_late_discharge
#print axioms NoThreeInLine.Closure.concretePaperSpecFull_stkResDevWinActual_tail_discharged
#print axioms NoThreeInLine.Closure.concretePaperSpecFull_stkFullActual_tail_discharged
#print axioms NoThreeInLine.Process.f2_ge_of_fullThreeBandKernel_abort_lt_one
#print axioms NoThreeInLine.Process.stateInvariant_step
#print axioms NoThreeInLine.Process.fullThreeBandTrans_validStep
#print axioms NoThreeInLine.Process.stepFromCoins_validStep
#print axioms NoThreeInLine.Process.sum_pathWeight_eq_one
#print axioms NoThreeInLine.Continuum.alphaRho_phase2_range_lt_of_fastQuadArr
#print axioms NoThreeInLine.Continuum.alphaRho_scaled_stage_lt_of_fastCheckStage
#print axioms NoThreeInLine.Continuum.fastCheckStageRangeArr_sound
#print axioms NoThreeInLine.Continuum.fastCheckQuadCert_eq_pureCheckQuadCert
#print axioms NoThreeInLine.Continuum.alphaRho_scaled_gridDensity_lt_one_sub_certEps0
#print axioms NoThreeInLine.Continuum.alphaRho_gridDensity_lt_one_of_pureQuadCert
#print axioms NoThreeInLine.Continuum.alphaRho_gridDensity_lt_one_of_leaf
#print axioms NoThreeInLine.Continuum.col_integral_le_pureDilatedColIntegral

open Lean

set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let std : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owners := #["certStageArr_eq", "certValArr_eq"]
  for i in [0:32] do
    let num := if i < 10 then "0" ++ toString i else toString i
    owners := owners.push ("chunk" ++ num ++ "_cover_ok")
    owners := owners.push ("chunk" ++ num ++ "_stages_ok")
  let phase : Array Name := owners.map fun n =>
    ("NoThreeInLine.Continuum.Phase2Cert." ++ n ++ "._native.native_decide.ax_1_1").toName
  let legacyOwners := #["checkMaxCellM400_true", "checkRowsM400_true", "checkColsM400_true",
    "checkDiagPosM400_true", "checkDiagNegM400_true", "checkHalfHPosM400_true",
    "checkHalfHNegM400_true", "checkHalfVPosM400_true", "checkHalfVNegM400_true",
    "checkTotalSumM400_true", "tightestLeaf_val_eq"]
  let legacy : Array Name := legacyOwners.map fun n =>
    mkPrivateNameCore `NoThreeInLine.Continuum.CertM400Global
      ("NoThreeInLine.Continuum." ++ n ++ "._native.native_decide.ax_1_1").toName
  unless phase.size == 66 && legacy.size == 11 do
    throwError "invalid native-check inventory"
  let pureTargets : Array Name := #[
    `paperMainTarget_from_phase2Cert,
    `NoThreeInLine.Closure.concretePaperFullFourTails_of_phase2Cert,
    `NoThreeInLine.Closure.thm14_prob_one_of_phase2Cert,
    `NoThreeInLine.Closure.paperMainTarget_of_phase2Cert,
    `NoThreeInLine.Closure.concretePaperSpecFull_paperMainTarget,
    `NoThreeInLine.Closure.concretePaperSpecFull_thm14_prob_one,
    `NoThreeInLine.Closure.concretePaperSpecFull_prob_abort_le_four_paper_tails,
    `NoThreeInLine.Closure.stkRes_weighted_late_lo_discharge,
    `NoThreeInLine.Closure.stkRes_weighted_late_discharge,
    `NoThreeInLine.Closure.concretePaperSpecFull_stkResDevWinActual_tail_discharged,
    `NoThreeInLine.Closure.concretePaperSpecFull_stkFullActual_tail_discharged,
    `NoThreeInLine.Process.f2_ge_of_fullThreeBandKernel_abort_lt_one,
    `NoThreeInLine.Process.stateInvariant_step,
    `NoThreeInLine.Process.fullThreeBandTrans_validStep,
    `NoThreeInLine.Process.stepFromCoins_validStep,
    `NoThreeInLine.Process.sum_pathWeight_eq_one,
    `NoThreeInLine.Continuum.alphaRho_phase2_range_lt_of_fastQuadArr,
    `NoThreeInLine.Continuum.alphaRho_scaled_stage_lt_of_fastCheckStage,
    `NoThreeInLine.Continuum.fastCheckStageRangeArr_sound,
    `NoThreeInLine.Continuum.fastCheckQuadCert_eq_pureCheckQuadCert,
    `NoThreeInLine.Continuum.alphaRho_scaled_gridDensity_lt_one_sub_certEps0,
    `NoThreeInLine.Continuum.alphaRho_gridDensity_lt_one_of_pureQuadCert,
    `NoThreeInLine.Continuum.alphaRho_gridDensity_lt_one_of_leaf,
    `NoThreeInLine.Continuum.col_integral_le_pureDilatedColIntegral]
  let closedTargets : Array Name := #[
    `paperMainTarget_unconditional,
    `NoThreeInLine.Closure.paperMainTarget_unconditional,
    `NoThreeInLine.Closure.phase2CertProp_proved,
    `NoThreeInLine.Continuum.phase2Cert_proved,
    `NoThreeInLine.Closure.concretePaperFullFourTails_unconditional,
    `NoThreeInLine.Closure.thm14_unconditional,
    `NoThreeInLine.Closure.exactFloorPointCount_unconditional,
    `NoThreeInLine.Closure.f2_gt_coeff_unconditional,
    `NoThreeInLine.Closure.f2_strict_unconditional,
    `NoThreeInLine.Closure.sharp_qSl_exit_unconditional]
  for t in pureTargets do
    unless env.contains t do throwError "missing pure reduction {t}"
    let axs ← collectAxioms t
    unless axs.all (fun a => std.contains a) do
      throwError "unexpected reduction dependencies in {t}: {axs}"
    IO.println s!"REDUCTION {t} count={axs.size}"
  for t in closedTargets do
    unless env.contains t do throwError "missing closed target {t}"
    let axs ← collectAxioms t
    let expected := std ++ phase
    unless axs.size == expected.size && axs.all (fun a => expected.contains a) &&
        expected.all (fun a => axs.contains a) do
      throwError "wrong dependencies in {t}: {axs}"
    IO.println s!"CLOSED {t} standard=3 phase=66"
  for t in owners, x in phase do
    let n := ("NoThreeInLine.Continuum.Phase2Cert." ++ t).toName
    unless env.contains n && env.contains x do throwError "missing certificate {n} or {x}"
    let axs ← collectAxioms n
    let extra := axs.filter (fun a => !(std.contains a))
    unless extra == #[x] do throwError "wrong axiom for {n}: {extra}"
  let mut mods : Nat := 0
  let mut proofs : Nat := 0
  let mut seen : Array Name := #[]
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if !(`NoThreeInLine).isPrefixOf modName then continue
    mods := mods + 1
    for c in data.constants do
      let v := c.value? true
      if c.isTheorem then
        if v.isNone then throwError "missing theorem value {c.name}"
        proofs := proofs + 1
      if c.type.hasSorry || v.any (·.hasSorry) then
        throwError "sorry placeholder in {c.name}"
      if c.isAxiom then
        if seen.contains c.name then throwError "duplicate axiom {c.name}"
        if modName == `NoThreeInLine.Continuum.CertM400Global then
          unless legacy.contains c.name do throwError "unexpected legacy axiom {c.name}"
        else
          unless phase.contains c.name do throwError "unexpected project axiom {c.name}"
        seen := seen.push c.name
  unless mods == 516 && proofs != 0 && seen.size == 77 &&
      (phase ++ legacy).all (fun a => seen.contains a) do
    throwError "inventory mismatch: {mods} project modules, {proofs} proofs, {seen.size} axioms"
  IO.println s!"INDEPENDENT_AUDIT_OK modules={mods} proofs={proofs} project=77 main=66"
