import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `5` (rows `[160, 192)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_5 :
    allBinNat 400 checkSupportRow 5 160 = true := rfl

end NoThreeInLine.Continuum
