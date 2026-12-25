import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `11` (rows `[352, 384)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_11 :
    allBinNat 400 checkSupportRow 5 352 = true := rfl

end NoThreeInLine.Continuum
