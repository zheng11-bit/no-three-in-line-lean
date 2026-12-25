"""Generate symmetry-accelerated 32-item parallel pure-kernel chunks for PureDirCap (ZERO native_decide)."""
import os

ROOT = os.path.join("NoThreeInLine", "Continuum", "PureDirCap")
os.makedirs(ROOT, exist_ok=True)


def write_file(path, content):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            if f.read() == content:
                return
    with open(path, "w", encoding="utf-8") as f:
        f.write(content)


def gen_range_chunks(prefix, bound, depth, fn_expr, thm_name, import_mod="NoThreeInLine.Continuum.PureDirCapCore"):
    step = 1 << depth
    chunks = []
    lo = 0
    idx = 0
    while lo < bound:
        mod_name = f"{prefix}Chunk{idx}"
        chunks.append((idx, lo, mod_name))
        code = f"""import {import_mod}

/-! Pure-kernel chunk `{idx}` (`[{lo}, {min(lo + step, bound)})`) for `{prefix}` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem {thm_name}_{idx} :
    allBinNat {bound} ({fn_expr}) {depth} {lo} = true := rfl

end NoThreeInLine.Continuum
"""
        write_file(os.path.join(ROOT, f"{mod_name}.lean"), code)
        lo += step
        idx += 1
    return chunks, step


def gen_dispatch_proof(chunks, step, bound, fn_expr, thm_name, depth, idx_var):
    lines = []
    for i, (idx, lo, _) in enumerate(chunks):
        hi = min(lo + step, bound)
        if i == len(chunks) - 1:
            lines.append(f"  exact allBinNat_sound {bound} ({fn_expr}) {depth} {lo} {thm_name}_{idx} {idx_var} (by omega) (by omega) (by omega)")
        else:
            lines.append(f"  if h{idx} : {idx_var} < {hi} then")
            lines.append(f"    exact allBinNat_sound {bound} ({fn_expr}) {depth} {lo} {thm_name}_{idx} {idx_var} (by omega) (by omega) (by omega)")
            lines.append(f"  else")
    return "\n".join(lines)


def main():
    # Remove obsolete SymChunk* / Symmetry.lean if present (cert_M400 has ±1 FP rounding diffs on LR mirror)
    for fn in os.listdir(ROOT):
        if fn.startswith("SymChunk") or fn == "Symmetry.lean":
            os.remove(os.path.join(ROOT, fn))

    # 1. Transpose (13 chunks of 32 rows)
    tr_fn = "fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))"
    tr_chunks, tr_step = gen_range_chunks("Trans", 400, 5, tr_fn, "checkTrans_chunk")
    tr_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in tr_chunks)
    tr_dispatch = gen_dispatch_proof(tr_chunks, tr_step, 400, tr_fn, "checkTrans_chunk", 5, "u")
    write_file(os.path.join(ROOT, "Transpose.lean"), f"""{tr_imports}

/-! Pure-kernel proof of `IsTranspose 400 certValArray certValArrayT` and column capacity `≤ 7984011` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem certValGrid_row_depth2 (u : ℕ) (hu : u < 400) :
    (certValGrid.get512 u).HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 _
    (Vec8.allIdx400_sound (fun _ r => r.checkDepth 2) certValGrid_hasDepth2 rfl u hu)

private theorem checkTrans_row_true (u : ℕ) (hu : u < 400) :
    (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val)) = true := by
{tr_dispatch}

/-- Pure-kernel (ZERO `native_decide`, ZERO axioms!) proof of `IsTranspose 400 certValArray certValArrayT`. -/
theorem certValArray_isTranspose_pure : IsTranspose 400 certValArray certValArrayT := by
  unfold certValArray certValArrayT
  apply isTranspose_gridTreeToArray
  intro u hu v hv
  have hRow := checkTrans_row_true u hu
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2 u hu) hRow v hv
  exact decide_eq_true_eq.mp hCell

/-- Pure-kernel column-sum capacity bound `≤ 7984011` on `certValArray` (ZERO `native_decide`). -/
theorem certValArray_cols_pure : ∀ v < 400, gridColSum 400 certValArray v ≤ 7984011 := by
  intro v hv
  have hEq : gridColSum 400 certValArray v = gridRowSum 400 certValArrayT v := by
    unfold gridColSum gridRowSum
    apply Finset.sum_congr rfl; intro u hu
    exact (certValArray_isTranspose_pure v hv u (Finset.mem_range.mp hu)).symm
  rw [hEq]
  exact certValArrayT_rows_pure v hv

end NoThreeInLine.Continuum
""")

    # 2. DiagPos (26 chunks of 32 lines)
    dp_fn = "fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)"
    dp_chunks, dp_step = gen_range_chunks("DiagPos", 801, 5, dp_fn, "checkDiagPos_chunk")
    dp_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in dp_chunks)
    dp_dispatch = gen_dispatch_proof(dp_chunks, dp_step, 801, dp_fn, "checkDiagPos_chunk", 5, "kp")
    write_file(os.path.join(ROOT, "DiagPos.lean"), f"""{dp_imports}

/-! Pure-kernel proof of slope `+1` diagonal capacity `≤ 5548019` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkDiagPos_kp_true (kp : ℕ) (hkp : kp < 801) :
    decide (fastDiagPos400 certValGrid kp ≤ 5548019) = true := by
{dp_dispatch}

theorem certValArray_diagPos_pure : ∀ k : ℤ, gridDiagPosSum 400 certValArray k ≤ 5548019 := by
  intro k
  by_cases hIn : -400 ≤ k ∧ k ≤ 400
  · unfold certValArray
    rw [← fastDiagPos400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkDiagPos_kp_true (k + 400).toNat (by omega))
  · have hZero : gridDiagPosSum 400 certValArray k = 0 := by
      unfold gridDiagPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
""")

    # 3. DiagNeg (26 chunks of 32 lines)
    dn_fn = "fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)"
    dn_chunks, dn_step = gen_range_chunks("DiagNeg", 801, 5, dn_fn, "checkDiagNeg_chunk")
    dn_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in dn_chunks)
    dn_dispatch = gen_dispatch_proof(dn_chunks, dn_step, 801, dn_fn, "checkDiagNeg_chunk", 5, "kn")
    write_file(os.path.join(ROOT, "DiagNeg.lean"), f"""{dn_imports}

/-! Pure-kernel proof of slope `-1` anti-diagonal capacity `≤ 5548019` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkDiagNeg_kn_true (kn : ℕ) (hkn : kn < 801) :
    decide (fastDiagNeg400 certValGrid kn ≤ 5548019) = true := by
{dn_dispatch}

theorem certValArray_diagNeg_pure : ∀ k : ℤ, gridDiagNegSum 400 certValArray k ≤ 5548019 := by
  intro k
  by_cases hIn : 0 ≤ k ∧ k ≤ 800
  · unfold certValArray
    rw [← fastDiagNeg400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkDiagNeg_kn_true k.toNat (by omega))
  · have hZero : gridDiagNegSum 400 certValArray k = 0 := by
      unfold gridDiagNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
""")

    # 4. HalfHPos (38 chunks of 32 lines)
    hhp_fn = "fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)"
    hhp_chunks, hhp_step = gen_range_chunks("HalfHPos", 1205, 5, hhp_fn, "checkHalfHPos_chunk")
    hhp_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in hhp_chunks)
    hhp_dispatch = gen_dispatch_proof(hhp_chunks, hhp_step, 1205, hhp_fn, "checkHalfHPos_chunk", 5, "kp")
    write_file(os.path.join(ROOT, "HalfHPos.lean"), f"""{hhp_imports}

/-! Pure-kernel proof of slope `+1/2` capacity `≤ 7797896` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfHPos_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfPos400 certValGrid kp ≤ 7797896) = true := by
{hhp_dispatch}

theorem certValArray_halfHPos_pure : ∀ k : ℤ, gridHalfPosSum 400 certValArray k ≤ 7797896 := by
  intro k
  by_cases hIn : -402 ≤ k ∧ k ≤ 802
  · unfold certValArray
    rw [← fastHalfPos400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfHPos_kp_true (k + 402).toNat (by omega))
  · have hZero : gridHalfPosSum 400 certValArray k = 0 := by
      unfold gridHalfPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
""")

    # 5. HalfHNeg (38 chunks of 32 lines)
    hhn_fn = "fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)"
    hhn_chunks, hhn_step = gen_range_chunks("HalfHNeg", 1205, 5, hhn_fn, "checkHalfHNeg_chunk")
    hhn_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in hhn_chunks)
    hhn_dispatch = gen_dispatch_proof(hhn_chunks, hhn_step, 1205, hhn_fn, "checkHalfHNeg_chunk", 5, "kp")
    write_file(os.path.join(ROOT, "HalfHNeg.lean"), f"""{hhn_imports}

/-! Pure-kernel proof of slope `-1/2` capacity `≤ 7797896` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfHNeg_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfNeg400 certValGrid kp ≤ 7797896) = true := by
{hhn_dispatch}

theorem certValArray_halfHNeg_pure : ∀ k : ℤ, gridHalfNegSum 400 certValArray k ≤ 7797896 := by
  intro k
  by_cases hIn : -2 ≤ k ∧ k ≤ 1202
  · unfold certValArray
    rw [← fastHalfNeg400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfHNeg_kp_true (k + 2).toNat (by omega))
  · have hZero : gridHalfNegSum 400 certValArray k = 0 := by
      unfold gridHalfNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
""")

    # 6. HalfVPos (38 chunks of 32 lines)
    hvp_fn = "fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)"
    hvp_chunks, hvp_step = gen_range_chunks("HalfVPos", 1205, 5, hvp_fn, "checkHalfVPos_chunk")
    hvp_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in hvp_chunks)
    hvp_dispatch = gen_dispatch_proof(hvp_chunks, hvp_step, 1205, hvp_fn, "checkHalfVPos_chunk", 5, "kp")
    write_file(os.path.join(ROOT, "HalfVPos.lean"), f"""{hvp_imports}

/-! Pure-kernel proof of slope `+2` capacity `≤ 7797896` on `certValArrayT` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfVPos_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfPos400 certValGridT kp ≤ 7797896) = true := by
{hvp_dispatch}

theorem certValArray_halfVPos_pure : ∀ k : ℤ, gridHalfPosSum 400 certValArrayT k ≤ 7797896 := by
  intro k
  by_cases hIn : -402 ≤ k ∧ k ≤ 802
  · unfold certValArrayT
    rw [← fastHalfPos400_eq certValGridT_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfVPos_kp_true (k + 402).toNat (by omega))
  · have hZero : gridHalfPosSum 400 certValArrayT k = 0 := by
      unfold gridHalfPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
""")

    # 7. HalfVNeg (38 chunks of 32 lines)
    hvn_fn = "fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)"
    hvn_chunks, hvn_step = gen_range_chunks("HalfVNeg", 1205, 5, hvn_fn, "checkHalfVNeg_chunk")
    hvn_imports = "\n".join(f"import NoThreeInLine.Continuum.PureDirCap.{m}" for _, _, m in hvn_chunks)
    hvn_dispatch = gen_dispatch_proof(hvn_chunks, hvn_step, 1205, hvn_fn, "checkHalfVNeg_chunk", 5, "kp")
    write_file(os.path.join(ROOT, "HalfVNeg.lean"), f"""{hvn_imports}

/-! Pure-kernel proof of slope `-2` capacity `≤ 7797896` on `certValArrayT` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfVNeg_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfNeg400 certValGridT kp ≤ 7797896) = true := by
{hvn_dispatch}

theorem certValArray_halfVNeg_pure : ∀ k : ℤ, gridHalfNegSum 400 certValArrayT k ≤ 7797896 := by
  intro k
  by_cases hIn : -2 ≤ k ∧ k ≤ 1202
  · unfold certValArrayT
    rw [← fastHalfNeg400_eq certValGridT_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfVNeg_kp_true (k + 2).toNat (by omega))
  · have hZero : gridHalfNegSum 400 certValArrayT k = 0 := by
      unfold gridHalfNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
""")

    total = len(tr_chunks) + len(dp_chunks) + len(dn_chunks) + len(hhp_chunks) + len(hhn_chunks) + len(hvp_chunks) + len(hvn_chunks)
    print(f"Generated PureDirCap chunks: Trans={len(tr_chunks)}, DiagPos={len(dp_chunks)}, DiagNeg={len(dn_chunks)}, "
          f"HalfHPos={len(hhp_chunks)}, HalfHNeg={len(hhn_chunks)}, HalfVPos={len(hvp_chunks)}, HalfVNeg={len(hvn_chunks)} "
          f"(total={total} chunks, ZERO native_decide!)")


if __name__ == "__main__":
    main()
