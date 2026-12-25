import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `4` (`m ∈ [128, 160)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_4_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 128 = 2345082187360 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_4_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 128 = 981221475846 := rfl

end NoThreeInLine.Continuum
