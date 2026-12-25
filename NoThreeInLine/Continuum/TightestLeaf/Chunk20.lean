import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `20` (`m ∈ [640, 672)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_20_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 640 = 73222252016847 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_20_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 640 = 8967651458142 := rfl

end NoThreeInLine.Continuum
