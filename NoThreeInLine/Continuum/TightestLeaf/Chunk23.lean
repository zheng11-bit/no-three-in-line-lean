import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `23` (`m ∈ [736, 768)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_23_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 736 = 69287353305420 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_23_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 736 = 11647844309612 := rfl

end NoThreeInLine.Continuum
