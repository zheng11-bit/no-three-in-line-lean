import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `3` (`m ∈ [96, 128)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_3_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 96 = 1943467600624 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_3_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 96 = 1004466445576 := rfl

end NoThreeInLine.Continuum
