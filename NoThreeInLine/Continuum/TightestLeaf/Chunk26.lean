import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `26` (`m ∈ [832, 864)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_26_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 832 = 74627758112894 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_26_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 832 = 15724132131353 := rfl

end NoThreeInLine.Continuum
