import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `0` (`m ∈ [0, 32)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_0_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 0 = 1211500681435 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_0_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 0 = 1058135660025 := rfl

end NoThreeInLine.Continuum
