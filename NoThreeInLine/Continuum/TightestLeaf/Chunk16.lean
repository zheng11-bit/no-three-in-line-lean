import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `16` (`m ∈ [512, 544)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_16_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 512 = 82438629498510 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_16_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 512 = 3887214062975 := rfl

end NoThreeInLine.Continuum
