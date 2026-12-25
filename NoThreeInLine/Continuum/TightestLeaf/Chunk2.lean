import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `2` (`m ∈ [64, 96)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_2_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 64 = 1637219456696 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_2_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 64 = 1025379752614 := rfl

end NoThreeInLine.Continuum
