import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `11` (`m ∈ [352, 384)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_11_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 352 = 17447924248522 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_11_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 352 = 806950458618 := rfl

end NoThreeInLine.Continuum
