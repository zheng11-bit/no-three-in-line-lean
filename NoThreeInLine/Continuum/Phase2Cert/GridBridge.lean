import NoThreeInLine.Continuum.Phase2Cert.GridArrays
import NoThreeInLine.Continuum.QuadtreeFast

/-!
# One-Time Array Equivalence Bridge (`Phase2Cert.GridBridge`)

Proves ONCE for the entire project that the zero-Mathlib packed arrays `certStageArr` and
`certValArr` equal `gridTreeToArray 400 certStageGrid` and `gridTreeToArray 400 certValGrid`.
This isolates the ~53s `Vec8` tree evaluation of `CertM400SparseSchedule` to a SINGLE module
instead of repeating it across all 32 certificate chunks.
-/

namespace NoThreeInLine.Continuum.Phase2Cert

theorem certStageArr_eq :
    certStageArr = gridTreeToArray 400 certStageGrid := by
  native_decide

theorem certValArr_eq :
    certValArr = gridTreeToArray 400 certValGrid := by
  native_decide

end NoThreeInLine.Continuum.Phase2Cert
