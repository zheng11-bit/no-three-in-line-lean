import NoThreeInLine.Closure.ConcreteStkDevLateHi
import NoThreeInLine.Closure.ConcreteStkDevLateLo
import NoThreeInLine.Closure.ConcreteStkDevLateGrid

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

theorem stkRes_weighted_late_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_l C_bj : ℝ) (hCwtl : 1 ≤ C_wt_l) (hCbj : 0 ≤ C_bj) :
    stkResWeightedLateProp hM hDiv80k hMSize q hQD D₀ C_wt_l C_bj hCwtl hCbj :=
  stkRes_weighted_late_discharge_of_bounds hM hDiv80k hMSize q hQD D₀ C_wt_l C_bj hCwtl hCbj
    (stkRes_weighted_late_hi_discharge hM hDiv80k hMSize q hQD D₀ C_wt_l C_bj hCwtl hCbj)
    (stkRes_weighted_late_lo_discharge hM hDiv80k hMSize q hQD D₀ C_wt_l C_bj hCwtl hCbj)

end NoThreeInLine.Closure
