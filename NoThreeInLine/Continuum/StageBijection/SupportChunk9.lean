import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `9` (rows `[288, 320)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_9 :
    allBinNat 400 checkSupportRow 5 288 = true := rfl

end NoThreeInLine.Continuum
