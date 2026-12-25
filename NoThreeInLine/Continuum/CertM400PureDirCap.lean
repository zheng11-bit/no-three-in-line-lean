import NoThreeInLine.Continuum.PureDirCap.Transpose
import NoThreeInLine.Continuum.PureDirCap.DiagPos
import NoThreeInLine.Continuum.PureDirCap.DiagNeg
import NoThreeInLine.Continuum.PureDirCap.HalfHPos
import NoThreeInLine.Continuum.PureDirCap.HalfHNeg
import NoThreeInLine.Continuum.PureDirCap.HalfVPos
import NoThreeInLine.Continuum.PureDirCap.HalfVNeg

/-!
# 100% Pure-Kernel All-Primitive-Direction Capacity Theorem (Theorem 1.2 / Proposition 2.4)

**ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry`** — replaces every single
`native_decide` global capacity check in `CertM400Global.lean` with kernel-checked `Vec8` proofs!
-/

namespace NoThreeInLine.Continuum

open NoThreeInLine NoThreeInLineCert

private lemma certValArray_maxCell_flat : ∀ i < 400 * 400, certValArray[i]! ≤ 42731 := by
  intro i hi
  have hEq : (i / 400) * 400 + i % 400 = i := by omega
  rw [← hEq]
  exact certValArray_maxCell_pure (i / 400) (by omega) (i % 400) (by omega)

/-- **Theorem 1.2 All-Primitive-Direction Capacity — 100% PURE KERNEL (ZERO `native_decide`, ZERO `Lean.ofReduceBool`)!**
    For EVERY primitive vector `d : ℤ × ℤ` and EVERY `(x, y) ∈ ℝ²`,
    `lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir`, and `< 1 / 4` whenever `rInfVec d ≥ 18`! -/
theorem certM400_all_directions_pure (d : ℤ × ℤ) (hPrim : IsPrimitiveVec d) (x y : ℝ) :
    lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir ∧
    (18 ≤ rInfVec d → lambdaLine rhoTildeM400Tree d x y < 1 / 4) :=
  directional_capacity_all_primitive_M400 certValArray certValArrayT
    certValArray_isTranspose_pure
    certValArray_maxCell_flat
    certValArray_rows_pure
    certValArray_cols_pure
    certValArray_diagPos_pure
    certValArray_diagNeg_pure
    certValArray_halfHPos_pure
    certValArray_halfHNeg_pure
    certValArray_halfVPos_pure
    certValArray_halfVNeg_pure
    d hPrim x y

end NoThreeInLine.Continuum
