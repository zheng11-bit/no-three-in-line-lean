import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `31` (`m ∈ [992, 1024)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_31_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 992 = 45033611287349 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_31_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 992 = 35997261643075 := rfl

end NoThreeInLine.Continuum
