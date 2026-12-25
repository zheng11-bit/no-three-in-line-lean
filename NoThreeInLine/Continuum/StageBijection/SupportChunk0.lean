import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `0` (rows `[0, 32)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_0 :
    allBinNat 400 checkSupportRow 5 0 = true := rfl

end NoThreeInLine.Continuum
