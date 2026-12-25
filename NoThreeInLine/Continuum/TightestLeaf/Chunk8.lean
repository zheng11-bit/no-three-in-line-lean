import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `8` (`m ∈ [256, 288)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_8_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 256 = 6166318456386 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_8_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 256 = 881475078311 := rfl

end NoThreeInLine.Continuum
