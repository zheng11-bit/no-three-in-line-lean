import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `29` (`m ∈ [928, 960)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_29_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 928 = 66875590630300 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_29_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 928 = 26948342506402 := rfl

end NoThreeInLine.Continuum
