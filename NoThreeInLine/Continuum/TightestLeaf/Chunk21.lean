import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `21` (`m ∈ [672, 704)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_21_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 672 = 71545667924132 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_21_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 672 = 9791196404082 := rfl

end NoThreeInLine.Continuum
