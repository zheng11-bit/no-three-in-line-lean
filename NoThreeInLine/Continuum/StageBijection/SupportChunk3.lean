import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `3` (rows `[96, 128)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_3 :
    allBinNat 400 checkSupportRow 5 96 = true := rfl

end NoThreeInLine.Continuum
