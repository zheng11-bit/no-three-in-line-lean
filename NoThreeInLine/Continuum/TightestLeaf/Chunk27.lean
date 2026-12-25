import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `27` (`m ∈ [864, 896)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_27_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 864 = 73224877259318 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_27_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 864 = 19273262447962 := rfl

end NoThreeInLine.Continuum
