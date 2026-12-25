import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `12` (rows `[384, 400)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_12 :
    allBinNat 400 checkSupportRow 5 384 = true := rfl

end NoThreeInLine.Continuum
