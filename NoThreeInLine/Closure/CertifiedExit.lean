import NoThreeInLine.Closure.SharpQSlExit
import NoThreeInLine.Continuum.Phase2Cert

/-! A standalone consequence of the certificate that does not import the stacking proofs. -/
namespace NoThreeInLine.Closure

open Classical NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Geometry

/-- The bound holds up to the inclusive exit tick, including a possible final ceiling tick. -/
theorem sharp_qSl_exit_unconditional :
    let p := certScheduleBaseActual
    ∃ M : ℕ, 0 < M ∧ ∀ {M_dir : ℕ}, M ≤ M_dir →
      ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ (hn : 0 < n),
        let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
        ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c :=
  exists_params_sharp_qSl_exit NoThreeInLine.Continuum.phase2Cert_proved

end NoThreeInLine.Closure
