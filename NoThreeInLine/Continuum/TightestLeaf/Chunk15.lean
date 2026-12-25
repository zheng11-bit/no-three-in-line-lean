import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `15` (`m ∈ [480, 512)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_15_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 480 = 85285822671921 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_15_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 480 = 2075419133073 := rfl

end NoThreeInLine.Continuum
