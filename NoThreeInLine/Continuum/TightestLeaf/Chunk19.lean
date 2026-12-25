import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `19` (`m ∈ [608, 640)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_19_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 608 = 75160543879296 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_19_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 608 = 7891226735256 := rfl

end NoThreeInLine.Continuum
