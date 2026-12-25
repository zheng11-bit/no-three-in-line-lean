import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `4` (rows `[128, 160)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_4 :
    allBinNat 400 checkSupportRow 5 128 = true := rfl

end NoThreeInLine.Continuum
