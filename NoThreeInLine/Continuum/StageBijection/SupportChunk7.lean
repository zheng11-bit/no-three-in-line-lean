import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `7` (rows `[224, 256)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_7 :
    allBinNat 400 checkSupportRow 5 224 = true := rfl

end NoThreeInLine.Continuum
