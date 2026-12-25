import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `10` (`m ∈ [320, 352)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_10_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 320 = 12487651386825 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_10_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 320 = 830888850059 := rfl

end NoThreeInLine.Continuum
