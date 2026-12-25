import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `7` (`m ∈ [224, 256)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_7_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 224 = 4686161873239 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_7_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 224 = 906963652751 := rfl

end NoThreeInLine.Continuum
