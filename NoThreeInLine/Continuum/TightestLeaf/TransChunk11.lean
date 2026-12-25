import NoThreeInLine.Continuum.TightestLeaf.Grid370

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkG370Trans_chunk_11 :
    allBinNat 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 352 = true := rfl

end NoThreeInLine.Continuum
