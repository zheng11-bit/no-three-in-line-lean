import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `28` (`m ∈ [896, 928)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_28_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 896 = 70665127099630 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_28_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 896 = 23139400643695 := rfl

end NoThreeInLine.Continuum
