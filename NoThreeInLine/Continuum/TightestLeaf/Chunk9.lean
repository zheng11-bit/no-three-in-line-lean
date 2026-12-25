import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `9` (`m ∈ [288, 320)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_9_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 288 = 8654372300604 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_9_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 288 = 855949985478 := rfl

end NoThreeInLine.Continuum
