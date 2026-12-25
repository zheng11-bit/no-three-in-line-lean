import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `24` (`m ∈ [768, 800)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_24_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 768 = 69205671815090 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_24_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 768 = 12073815441057 := rfl

end NoThreeInLine.Continuum
