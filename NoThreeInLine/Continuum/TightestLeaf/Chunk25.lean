import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `25` (`m ∈ [800, 832)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_25_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 800 = 72486675920454 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_25_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 800 = 12700953853595 := rfl

end NoThreeInLine.Continuum
