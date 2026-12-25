import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `18` (`m ∈ [576, 608)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_18_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 576 = 77404978147604 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_18_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 576 = 6672251850042 := rfl

end NoThreeInLine.Continuum
