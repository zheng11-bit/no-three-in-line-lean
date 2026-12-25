import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `6` (`m ∈ [192, 224)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_6_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 192 = 3634912279131 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_6_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 192 = 932192348670 := rfl

end NoThreeInLine.Continuum
