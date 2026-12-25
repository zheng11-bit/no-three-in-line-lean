import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `1` (rows `[32, 64)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_1 :
    allBinNat 400 checkSupportRow 5 32 = true := rfl

end NoThreeInLine.Continuum
