import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `30` (`m ∈ [960, 992)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_30_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 960 = 56804478414026 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_30_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 960 = 31071047522367 := rfl

end NoThreeInLine.Continuum
