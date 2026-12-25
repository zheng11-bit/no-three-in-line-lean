import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `5` (`m ∈ [160, 192)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_5_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 160 = 2886342987887 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_5_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 160 = 956964487947 := rfl

end NoThreeInLine.Continuum
