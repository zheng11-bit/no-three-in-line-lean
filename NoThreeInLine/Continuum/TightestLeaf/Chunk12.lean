import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `12` (`m ∈ [384, 416)`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_12_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 384 = 27196368417608 := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_12_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 384 = 784629268163 := rfl

end NoThreeInLine.Continuum
