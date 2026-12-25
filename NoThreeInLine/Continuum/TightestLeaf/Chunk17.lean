import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `17` (`m ∈ [544, 576)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_17_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 544 = 79724308248805 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_17_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 544 = 5367311020948 := rfl

end NoThreeInLine.Continuum
