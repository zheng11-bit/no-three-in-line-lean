import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `2` (rows `[64, 96)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_2 :
    allBinNat 400 checkSupportRow 5 64 = true := rfl

end NoThreeInLine.Continuum
