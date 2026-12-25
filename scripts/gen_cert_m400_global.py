"""
Reproducible generator for `NoThreeInLine/Continuum/CertM400Global.lean`
directly from `data/cert_M400_g2.5.txt`.

Generates the exact run-length-encoded M = 400, B = 10000 final certified density grid AND
the 0-based stage-370 grid (after adding the 371st of 594 Phase-2 batches), verifies ALL global
invariants (total mass = 2401248911 > 1.50003 * M^2 * B after c=1999/2000, peak cell <= 42731,
row/col <= 7984011, diagonals <= 5548019, half-slopes <= 7797896) AND recomputes the globally
tightest quadtree leaf `pureSubcellSupAlpha = 1684412402000684` directly from `gridStage370M400`
via Lean `native_decide`, instantiating `directional_capacity_all_primitive_M400`,
`gridDensity_total_mass`, `alphaRho_scaled_gridDensity_lt_one_sub_certEps0`, and
`AdmissibleContinuumSchedule` with ZERO `sorry`!
"""
import pathlib


def load_grids(cert_path: pathlib.Path, stage_snapshots=(369, 370)):
    lines = [l.strip() for l in cert_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    M, B, r0, d1, K = map(int, lines[0].split())
    grid = [0] * (M * M)
    for r in range(r0):
        for c in range(M):
            grid[r * M + c] = d1
    snapshots = {}
    idx = 1
    for s in range(K):
        cnt = int(lines[idx])
        idx += 1
        if cnt > 0:
            nums = list(map(int, lines[idx].split()))
            idx += 1
            for i in range(cnt):
                flat = nums[2 * i]
                iv = nums[2 * i + 1]
                if iv > 0:
                    grid[flat] += iv
        if s in stage_snapshots:
            snapshots[s] = list(grid)
    return M, B, r0, d1, K, grid, snapshots


def rle_encode(arr):
    runs = []
    i = 0
    n = len(arr)
    while i < n:
        v = arr[i]
        j = i + 1
        while j < n and arr[j] == v:
            j += 1
        runs.append((j - i, v))
        i = j
    return runs


def format_rle_blocks(runs):
    rle_chunks = []
    cur = []
    for cnt, val in runs:
        cur.append(f"{cnt}:{val}" if cnt > 1 else f"{val}")
        if len(cur) >= 40:
            rle_chunks.append(" ".join(cur))
            cur = []
    if cur:
        rle_chunks.append(" ".join(cur))
    chunks_per_str = 100
    str_blocks = []
    for i in range(0, len(rle_chunks), chunks_per_str):
        s = " ".join(rle_chunks[i : i + chunks_per_str])
        str_blocks.append(f'  "{s}"')
    return ",\n".join(str_blocks)


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    cert_path = root / "data" / "cert_M400_g2.5.txt"
    M, B, r0, d1, K, grid, snapshots = load_grids(cert_path, stage_snapshots=(369, 370))
    assert (M, B, r0, d1, K) == (400, 10000, 150, 19960, 594)
    gridT = [grid[c * M + r] for r in range(M) for c in range(M)]
    grid370 = snapshots[370]

    total_sum = sum(grid)
    max_cell = max(grid)
    max_row = max(sum(grid[u * M + v] for v in range(M)) for u in range(M))
    max_col = max(sum(grid[u * M + v] for u in range(M)) for v in range(M))
    max_diag_p = max(
        sum(grid[u * M + (k + u)] for u in range(M) if 0 <= k + u < M)
        for k in range(-M, M + 1)
    )
    max_diag_n = max(
        sum(grid[u * M + (k - u)] for u in range(M) if 0 <= k - u < M)
        for k in range(0, 2 * M + 1)
    )
    max_half_hp = max(
        sum(grid[u * M + ((k + u) // 2)] for u in range(M) if 0 <= (k + u) // 2 < M)
        for k in range(-M, 2 * M + 2)
    )
    max_half_hn = max(
        sum(grid[u * M + ((k - u) // 2)] for u in range(M) if 0 <= (k - u) // 2 < M)
        for k in range(0, 3 * M + 2)
    )
    max_half_vp = max(
        sum(gridT[u * M + ((k + u) // 2)] for u in range(M) if 0 <= (k + u) // 2 < M)
        for k in range(-M, 2 * M + 2)
    )
    max_half_vn = max(
        sum(gridT[u * M + ((k - u) // 2)] for u in range(M) if 0 <= (k - u) // 2 < M)
        for k in range(0, 3 * M + 2)
    )
    print(f"total_sum={total_sum} max_cell={max_cell} max_row={max_row} max_col={max_col}")
    print(f"max_diag=({max_diag_p}, {max_diag_n}) max_halfH=({max_half_hp}, {max_half_hn}) max_halfV=({max_half_vp}, {max_half_vn})")
    assert total_sum == 2401248911
    assert max_cell <= 42731
    assert max(max_row, max_col) <= 7984011
    assert max(max_diag_p, max_diag_n) <= 5548019
    assert max(max_half_hp, max_half_hn, max_half_vp, max_half_vn) <= 7797896

    runs_final = rle_encode(grid)
    runs_370 = rle_encode(grid370)
    print(f"RLE runs final: {len(runs_final)}, stage 370 (0-based): {len(runs_370)}")

    joined_blocks = format_rle_blocks(runs_final)
    joined_blocks_370 = format_rle_blocks(runs_370)

    lean_code = f'''import NoThreeInLine.Defs
import NoThreeInLine.Continuum.Schedule
import NoThreeInLine.Continuum.RadonBridge
import NoThreeInLine.Continuum.Phase1Analytic
import NoThreeInLine.Continuum.GridDensityInt
import NoThreeInLine.Continuum.DirectionalCap
import NoThreeInLine.Continuum.QuadtreeBridge
import NoThreeInLine.Closure.MainTheorem

/-!
# Concrete `M = 400` Global & Tightest-Leaf Certificate Instantiation (Theorem 1.2)

Auto-generated deterministically from `data/cert_M400_g2.5.txt` by `scripts/gen_cert_m400_global.py`.
Embeds BOTH the exact `400 × 400` final integer grid `gridFinalM400` AND the `0`-based stage-`370`
grid `gridStage370M400` (after adding the 371st of 594 Phase-2 batches), verifies all global bounds
(`totalSum = 2401248911`, `maxCell ≤ 42731`, `maxRC ≤ 7984011`, `maxDiag ≤ 5548019`,
`maxHalf ≤ 7797896`) AND recomputes `pureSubcellSupAlpha = 1684412402000684` directly from
`gridStage370M400` via `native_decide`, establishing:
1. Total scaled continuum mass `∫₀¹ ∫₀¹ rhoTildeM400 = certMass > 1.50003`;
2. All-primitive-direction capacity `< 2 - certEpsDir` (and `< 1/4` for `r_∞ ≥ 18`);
3. Direct real-analytic Radon subcriticality `alphaRho < 1 - certEps0` on the globally tightest
   quadtree leaf `(q = 2, N_s = 1024, a = 742, b = 729)` at 0-based stage `370`!

Trust boundary note: the finite `M = 400` grid evaluations in this file use `native_decide`
(`Lean.ofReduceBool`), whereas ALL analytic/combinatorial/probabilistic theorems in Part 1 of
`AxiomAudit.lean` use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
and full 594-stage / 283,803-leaf traversal is executed by `lake exe verify_cert`.
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open intervalIntegral NoThreeInLine NoThreeInLineCert NoThreeInLine.Closure

/-- Pure RLE decoder turning `"cnt:val"` / `"val"` tokens into a flat `Array ℕ`. -/
def decodeRLEBlocks (blocks : List String) : Array ℕ := Id.run do
  let mut out : Array ℕ := Array.mkEmpty 160000
  for blk in blocks do
    for tok in blk.splitOn " " do
      if !tok.isEmpty then
        match tok.splitOn ":" with
        | [cStr, vStr] =>
          let cnt := cStr.toNat!
          let val := vStr.toNat!
          for _ in [0 : cnt] do
            out := out.push val
        | [vStr] =>
          out := out.push vStr.toNat!
        | _ => pure ()
  return out

private def certM400RLEBlocks : List String := [
{joined_blocks}
]

private def certM400Stage370RLEBlocks : List String := [
{joined_blocks_370}
]

/-- Exact `400 × 400` final integer grid from `cert_M400_g2.5.txt` (`B = 10000`). -/
def gridFinalM400 : Array ℕ := decodeRLEBlocks certM400RLEBlocks

/-- Exact `400 × 400` transpose of `gridFinalM400`. -/
def gridTFinalM400 : Array ℕ := mkTranspose 400 gridFinalM400

/-- Exact `400 × 400` integer grid at `0`-based Phase-2 stage index `370` (after 371 of 594 batches). -/
def gridStage370M400 : Array ℕ := decodeRLEBlocks certM400Stage370RLEBlocks

/-- Exact `400 × 400` transpose of `gridStage370M400`. -/
def gridTStage370M400 : Array ℕ := mkTranspose 400 gridStage370M400

/-- Exact `c = 1999 / 2000` scaled continuum density on `[0, 1]²`. -/
noncomputable def rhoTildeM400 (p : ℝ × ℝ) : ℝ :=
  ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * gridDensity 400 10000 gridFinalM400 p

/-- Exact `c = 1999 / 2000` scaled continuum density at `0`-based Phase-2 stage `370`. -/
noncomputable def rhoTildeStage370M400 (p : ℝ × ℝ) : ℝ :=
  ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * gridDensity 400 10000 gridStage370M400 p

/-! ### Boolean Checkers Verified by `native_decide` and Bridged to Universal Quantifiers -/

private def checkMaxCellM400 : Bool :=
  (List.range (400 * 400)).all fun i => decide (gridFinalM400[i]! ≤ 42731)

private def checkRowsM400 : Bool :=
  (List.range 400).all fun u => decide (gridRowSum 400 gridFinalM400 u ≤ 7984011)

private def checkColsM400 : Bool :=
  (List.range 400).all fun v => decide (gridColSum 400 gridFinalM400 v ≤ 7984011)

private def checkDiagPosM400 : Bool :=
  (List.range 801).all fun i => decide (gridDiagPosSum 400 gridFinalM400 ((i : ℤ) - 400) ≤ 5548019)

private def checkDiagNegM400 : Bool :=
  (List.range 801).all fun i => decide (gridDiagNegSum 400 gridFinalM400 (i : ℤ) ≤ 5548019)

private def checkHalfHPosM400 : Bool :=
  (List.range 1205).all fun i => decide (gridHalfPosSum 400 gridFinalM400 ((i : ℤ) - 402) ≤ 7797896)

private def checkHalfHNegM400 : Bool :=
  (List.range 1205).all fun i => decide (gridHalfNegSum 400 gridFinalM400 ((i : ℤ) - 2) ≤ 7797896)

private def checkHalfVPosM400 : Bool :=
  (List.range 1205).all fun i => decide (gridHalfPosSum 400 gridTFinalM400 ((i : ℤ) - 402) ≤ 7797896)

private def checkHalfVNegM400 : Bool :=
  (List.range 1205).all fun i => decide (gridHalfNegSum 400 gridTFinalM400 ((i : ℤ) - 2) ≤ 7797896)

private def checkTotalSumM400 : Bool :=
  decide ((∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400, gridFinalM400[u * 400 + v]!) = 2401248911)

private theorem checkMaxCellM400_true : checkMaxCellM400 = true := by native_decide
private theorem checkRowsM400_true : checkRowsM400 = true := by native_decide
private theorem checkColsM400_true : checkColsM400 = true := by native_decide
private theorem checkDiagPosM400_true : checkDiagPosM400 = true := by native_decide
private theorem checkDiagNegM400_true : checkDiagNegM400 = true := by native_decide
private theorem checkHalfHPosM400_true : checkHalfHPosM400 = true := by native_decide
private theorem checkHalfHNegM400_true : checkHalfHNegM400 = true := by native_decide
private theorem checkHalfVPosM400_true : checkHalfVPosM400 = true := by native_decide
private theorem checkHalfVNegM400_true : checkHalfVNegM400 = true := by native_decide
private theorem checkTotalSumM400_true : checkTotalSumM400 = true := by native_decide

private theorem tightestLeaf_val_eq :
    pureSubcellSupAlpha gridStage370M400 gridTStage370M400 400 10000 2 1024 742 729 =
      1684412402000684 := by
  native_decide

private lemma gridFinalM400_maxCell : ∀ i < 400 * 400, gridFinalM400[i]! ≤ 42731 := fun i hi => by
  have h := (List.all_eq_true.mp checkMaxCellM400_true) i (List.mem_range.mpr hi)
  exact decide_eq_true_eq.mp h

private lemma gridFinalM400_rows : ∀ u < 400, gridRowSum 400 gridFinalM400 u ≤ 7984011 := fun u hu => by
  have h := (List.all_eq_true.mp checkRowsM400_true) u (List.mem_range.mpr hu)
  exact decide_eq_true_eq.mp h

private lemma gridFinalM400_cols : ∀ v < 400, gridColSum 400 gridFinalM400 v ≤ 7984011 := fun v hv => by
  have h := (List.all_eq_true.mp checkColsM400_true) v (List.mem_range.mpr hv)
  exact decide_eq_true_eq.mp h

private lemma gridFinalM400_diagPos : ∀ k : ℤ, gridDiagPosSum 400 gridFinalM400 k ≤ 5548019 := by
  intro k
  by_cases hIn : -400 ≤ k ∧ k ≤ 400
  · have h := (List.all_eq_true.mp checkDiagPosM400_true) (k + 400).toNat (List.mem_range.mpr (by omega))
    have hK : (((k + 400).toNat : ℕ) : ℤ) - 400 = k := by omega
    rw [hK] at h
    exact decide_eq_true_eq.mp h
  · have hZero : gridDiagPosSum 400 gridFinalM400 k = 0 := by
      unfold gridDiagPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

private lemma gridFinalM400_diagNeg : ∀ k : ℤ, gridDiagNegSum 400 gridFinalM400 k ≤ 5548019 := by
  intro k
  by_cases hIn : 0 ≤ k ∧ k ≤ 800
  · have h := (List.all_eq_true.mp checkDiagNegM400_true) k.toNat (List.mem_range.mpr (by omega))
    have hK : ((k.toNat : ℕ) : ℤ) = k := by omega
    rw [hK] at h
    exact decide_eq_true_eq.mp h
  · have hZero : gridDiagNegSum 400 gridFinalM400 k = 0 := by
      unfold gridDiagNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

private lemma gridFinalM400_halfHPos : ∀ k : ℤ, gridHalfPosSum 400 gridFinalM400 k ≤ 7797896 := by
  intro k
  by_cases hIn : -402 ≤ k ∧ k ≤ 802
  · have h := (List.all_eq_true.mp checkHalfHPosM400_true) (k + 402).toNat (List.mem_range.mpr (by omega))
    have hK : (((k + 402).toNat : ℕ) : ℤ) - 402 = k := by omega
    rw [hK] at h
    exact decide_eq_true_eq.mp h
  · have hZero : gridHalfPosSum 400 gridFinalM400 k = 0 := by
      unfold gridHalfPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

private lemma gridFinalM400_halfHNeg : ∀ k : ℤ, gridHalfNegSum 400 gridFinalM400 k ≤ 7797896 := by
  intro k
  by_cases hIn : -2 ≤ k ∧ k ≤ 1202
  · have h := (List.all_eq_true.mp checkHalfHNegM400_true) (k + 2).toNat (List.mem_range.mpr (by omega))
    have hK : (((k + 2).toNat : ℕ) : ℤ) - 2 = k := by omega
    rw [hK] at h
    exact decide_eq_true_eq.mp h
  · have hZero : gridHalfNegSum 400 gridFinalM400 k = 0 := by
      unfold gridHalfNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

private lemma gridFinalM400_halfVPos : ∀ k : ℤ, gridHalfPosSum 400 gridTFinalM400 k ≤ 7797896 := by
  intro k
  by_cases hIn : -402 ≤ k ∧ k ≤ 802
  · have h := (List.all_eq_true.mp checkHalfVPosM400_true) (k + 402).toNat (List.mem_range.mpr (by omega))
    have hK : (((k + 402).toNat : ℕ) : ℤ) - 402 = k := by omega
    rw [hK] at h
    exact decide_eq_true_eq.mp h
  · have hZero : gridHalfPosSum 400 gridTFinalM400 k = 0 := by
      unfold gridHalfPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

private lemma gridFinalM400_halfVNeg : ∀ k : ℤ, gridHalfNegSum 400 gridTFinalM400 k ≤ 7797896 := by
  intro k
  by_cases hIn : -2 ≤ k ∧ k ≤ 1202
  · have h := (List.all_eq_true.mp checkHalfVNegM400_true) (k + 2).toNat (List.mem_range.mpr (by omega))
    have hK : (((k + 2).toNat : ℕ) : ℤ) - 2 = k := by omega
    rw [hK] at h
    exact decide_eq_true_eq.mp h
  · have hZero : gridHalfNegSum 400 gridTFinalM400 k = 0 := by
      unfold gridHalfNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

/-- **Theorem 1.2 (All-Primitive-Direction Capacity for Concrete `M = 400` Certificate)**:
    For EVERY primitive direction `d : ℤ × ℤ` and EVERY `(x, y) ∈ ℝ²`,
    `lambdaLine rhoTildeM400 d x y < 2 - certEpsDir`, and `< 1 / 4` whenever `rInfVec d ≥ 18`! -/
theorem certM400_all_directions (d : ℤ × ℤ) (hPrim : IsPrimitiveVec d) (x y : ℝ) :
    lambdaLine rhoTildeM400 d x y < 2 - certEpsDir ∧
    (18 ≤ rInfVec d → lambdaLine rhoTildeM400 d x y < 1 / 4) :=
  directional_capacity_all_primitive_M400 gridFinalM400 gridTFinalM400
    (isTranspose_mkTranspose (by norm_num) gridFinalM400)
    gridFinalM400_maxCell gridFinalM400_rows gridFinalM400_cols
    gridFinalM400_diagPos gridFinalM400_diagNeg
    gridFinalM400_halfHPos gridFinalM400_halfHNeg
    gridFinalM400_halfVPos gridFinalM400_halfVNeg
    d hPrim x y

/-- **Theorem 1.2 (Exact Continuum Total Mass `> 1.50003` for Concrete `M = 400` Certificate)**! -/
theorem certM400_total_mass :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, rhoTildeM400 (x, y)) = certMass ∧
    (150003 : ℝ) / 100000 < certMass := by
  have hSum : (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400, gridFinalM400[u * 400 + v]!) = 2401248911 :=
    decide_eq_true_eq.mp checkTotalSumM400_true
  have hInt : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, rhoTildeM400 (x, y)) =
      ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gridDensity 400 10000 gridFinalM400 (x, y)) := by
    unfold rhoTildeM400
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hInt, gridDensity_total_mass (by norm_num) (by norm_num) gridFinalM400, hSum]
  refine ⟨?_, certMass_gt_target⟩
  unfold certScaleNum certScaleDen certMass
  norm_num

/-- **Globally Tightest Quadtree Leaf Recomputed & Bridged to Real Subcriticality (`certM400_tightest_leaf_subcritical`)**:
    Directly evaluates `pureSubcellSupAlpha = 1684412402000684` on the embedded `0`-based stage-`370`
    grid `gridStage370M400` (`q = 2, N_s = 1024`, dyadic subcell `(742, 729)`) via `native_decide`
    and applies `alphaRho_scaled_gridDensity_lt_one_sub_certEps0` to prove `alphaRho < 1 - certEps0`
    pointwise across the entire real subcell `[742/800, 743/800] × [729/800, 730/800]`! -/
theorem certM400_tightest_leaf_subcritical :
    pureSubcellSupAlpha gridStage370M400 gridTStage370M400 400 10000 2 1024 742 729 = 1684412402000684 ∧
    ∀ {{x y : ℝ}}, InRealDyadicBox 400 2 742 729 x y →
      alphaRho rhoTildeStage370M400 x y < 1 - certEps0 := by
  have hCert : pureCheckQuadCert gridStage370M400 gridTStage370M400 400 10000 2 742 729 (.leaf 1024) = true := by
    unfold pureCheckQuadCert
    rw [tightestLeaf_val_eq, tightest_leaf_M400_kernel_verified]
    decide
  refine ⟨tightestLeaf_val_eq, fun hBox => ?_⟩
  exact alphaRho_scaled_gridDensity_lt_one_sub_certEps0
    (by norm_num) (by norm_num) (by norm_num)
    gridStage370M400 gridTStage370M400
    (isTranspose_mkTranspose (by norm_num) gridStage370M400)
    (.leaf 1024) hCert hBox

/-- Concrete Mathlib-verified `AdmissibleContinuumSchedule` instantiated from `cert_M400_g2.5.txt`! -/
noncomputable def certM400Schedule : AdmissibleContinuumSchedule where
  ρ_final := rhoTildeM400
  ρ_phase1 := fun j p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
    phase1Density ((19960 : ℝ) / 10000) ((j : ℝ) * (((150 : ℝ) / 400) / 10000)) p
  ρ_tightest := rhoTildeStage370M400
  mass := certMass
  eps0 := certEps0
  epsDir := certEpsDir
  hEps0 := by unfold certEps0; norm_num
  hEpsDir := by unfold certEpsDir; norm_num
  hMassPos := by unfold certMass; norm_num
  hMassEq := certM400_total_mass.1
  hDirCap := certM400_all_directions
  hPhase1Subcrit := fun _ hj1 hjK _ _ hx0 hx1 hyLo hyHi =>
    (phase1_M400_complete hj1 hjK hx0 hx1 hyLo hyHi).2
  hTightestSubcrit := fun _ _ hBox =>
    certM400_tightest_leaf_subcritical.2 (by
      unfold InRealDyadicBox
      norm_num at hBox ⊢
      exact hBox)

end NoThreeInLine.Continuum
'''

    out_path = root / "NoThreeInLine" / "Continuum" / "CertM400Global.lean"
    out_path.write_text(lean_code, encoding="utf-8")
    print(f"WROTE {out_path} ({len(lean_code)} bytes, {len(lean_code.splitlines())} lines)")


if __name__ == "__main__":
    main()
