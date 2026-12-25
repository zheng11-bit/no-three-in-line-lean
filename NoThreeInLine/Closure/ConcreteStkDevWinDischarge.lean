import NoThreeInLine.Closure.ConcreteStkDevWinKernel
import NoThreeInLine.Closure.ConcreteStkDevCore
import NoThreeInLine.Closure.ConcreteStkDevEarly
import NoThreeInLine.Closure.ConcreteStkDevLate
import NoThreeInLine.Closure.ConcreteStkDevJoin
import NoThreeInLine.Closure.ConcreteStkDevWeights
import NoThreeInLine.Closure.ConcreteStkDevBounds

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

theorem concretePaperSpecFull_stkResDevWinActual_tail_discharged
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) :
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    ∃ N_win : ℕ, 100 ≤ N_win ∧ ∀ n ≥ N_win, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref ∧
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleExtBand1LineEarlyLower p.R0 γ j pref ∧
          ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 j pref ∧
          ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j.1 (pref (Fin.last j.1)) ∧
          PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1))) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r →
            stkResKAct (N := N) q r < j.1 → ¬ stkResRetired r j.1 (pref (Fin.last j.1)) →
            |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j.1 (pref (Fin.last j.1))| ≤
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j.1) →
        μ.probOf (fun ω =>
          prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω ≤ N ∧
          prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω ≤ prefixStop rStop ω) ≤
        stkResDevWinActualTailBound M_dir D₀ q n :=
  concretePaperSpecFull_stkResDevWinActual_tail_discharged_of_windows hM hDiv80k hMSize q hQD D₀
    (stkRes_weighted_early_discharge hM hDiv80k hMSize q hQD D₀)
    (stkRes_weighted_late_discharge hM hDiv80k hMSize q hQD D₀)

end NoThreeInLine.Closure
