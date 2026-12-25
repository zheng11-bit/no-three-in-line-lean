import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `10` (rows `[320, 352)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_10 :
    allBinNat 400 checkSupportRow 5 320 = true := rfl

end NoThreeInLine.Continuum
