import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `22` (`m ∈ [704, 736)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_22_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 704 = 70230495233236 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_22_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 704 = 10703704866309 := rfl

end NoThreeInLine.Continuum
