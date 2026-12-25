import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `8` (rows `[256, 288)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_8 :
    allBinNat 400 checkSupportRow 5 256 = true := rfl

end NoThreeInLine.Continuum
