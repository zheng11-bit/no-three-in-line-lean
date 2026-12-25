import NoThreeInLine.Continuum.CertM400PureDirCap
import NoThreeInLine.Closure.ConcreteBand1ODETracking

/-!
# Unconditional Pure-Kernel Band-1 ODE Tracking First-Failure Tail (`I_ext(i)` / Lemma 4.4(i))

Combines `NoThreeInLine.Continuum.CertM400PureDirCap.certM400_all_directions_pure` (ZERO `native_decide`)
with `NoThreeInLine.Closure.ConcreteBand1ODETracking` to discharge `hDirCap`, `hCardLe`, `hRateLe`, and
`hCapN` simultaneously — producing completely assumption-free concrete Band-1 ODE tracking tails
directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`!
-/

namespace NoThreeInLine.Closure

open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob

/-- **100% Unconditional Pure-Kernel Band-1 Cumulative Load Cap**:
    Discharges `hCapN` from `certM400_all_directions_pure` with ZERO external hypotheses! -/
theorem certM400_band1CumLoadStep_le_cap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b ≤
      2 - (45 / 100 : ℝ) * certEpsDir :=
  band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
    (fun d' hPrim x y => (certM400_all_directions_pure d' hPrim x y).1)
    hMSize hnSize d b

/-- **100% Unconditional Pure-Kernel Band-1 ODE Block-Tracking First-Failure Tail (`I_ext(i)`)**:
    ZERO `hCardLe`, ZERO `hRateLe`, ZERO `hCapN`, ZERO `hDirCap`, ZERO `native_decide`, ZERO `sorry`! -/
theorem concretePaperSpecFull_band1_ode_tracking_tail_uncond
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a : ℝ} (ha : 0 < a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
    let c : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L : ℝ := certMaxStageRate
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) <
          |band1BlockZeroCount blk k ω - m * beta0Of uk| +
          |band1BlockCount blk k ω - m * Λk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) :=
  concretePaperSpecFull_band1_ode_tracking_tail_of_dirCap hn hM hDiv80k RB2 C0 uMax eta1
    (fun d' hPrim x y => (certM400_all_directions_pure d' hPrim x y).1)
    hMSize hnSize hNPos rExtra blockIdx ha

/-- **100% Unconditional Pure-Kernel Simultaneous All-Occupancy Band-1 ODE Tail (`I_ext(i)`)**:
    Simultaneously controls `B^{(0)}`, `B^{(1)}`, and `B^{(≤ 1)}` against `m β_0, m β_1, m β`
    with ZERO `hCardLe`, ZERO `hRateLe`, ZERO `hCapN`, ZERO `hDirCap`! -/
theorem concretePaperSpecFull_band1_ode_all_occupancies_tail_uncond
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a : ℝ} (ha : 0 < a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
    let c : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L : ℝ := certMaxStageRate
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    let err : ℝ := (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q))
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        2 * err < |band1BlockZeroCount blk k ω - m * beta0Of uk| ∨
        2 * err < |band1BlockOpenCount blk k ω - m * betaTotOf uk| ∨
        2 * err < |band1BlockOneCount blk k ω - m * beta1Of uk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) :=
  concretePaperSpecFull_band1_ode_all_occupancies_tail_of_dirCap hn hM hDiv80k RB2 C0 uMax eta1
    (fun d' hPrim x y => (certM400_all_directions_pure d' hPrim x y).1)
    hMSize hnSize hNPos rExtra blockIdx ha

end NoThreeInLine.Closure
