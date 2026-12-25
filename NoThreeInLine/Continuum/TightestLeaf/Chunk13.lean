import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `13` (`m ∈ [416, 448)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_13_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 416 = 40933768223674 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_13_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 416 = 763997558115 := rfl

end NoThreeInLine.Continuum
