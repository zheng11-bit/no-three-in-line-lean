import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `6` (rows `[192, 224)`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_6 :
    allBinNat 400 checkSupportRow 5 192 = true := rfl

end NoThreeInLine.Continuum
