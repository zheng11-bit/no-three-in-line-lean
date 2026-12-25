"""
Deterministic generator for the 100% pure-kernel (ZERO `native_decide`, ZERO `Lean.ofReduceBool`)
verification of the globally tightest quadtree leaf `(stage 370, q = 2, nS = 1024, (742, 729))`
directly from `data/cert_M400_g2.5.txt` (`SHA-256: 71e27ae7284e10aeade753374350c84a93d52c5fd313861b923c2424b1b21bc8`)!

Emits:
- `NoThreeInLine/Continuum/TightestLeaf/Grid370.lean`
- `NoThreeInLine/Continuum/TightestLeaf/Chunk0.lean` .. `Chunk31.lean` (32 parallel modules!)
- `NoThreeInLine/Continuum/CertM400PureTightestLeaf.lean`
"""
import hashlib
import pathlib

QSCALE = 1000000

def ceil_div(n, d):
    return (n + d - 1) // d

def mk_vec8_nat(arr):
    padded = list(arr) + [0] * (512 - len(arr))
    def build(lo, stride):
        if stride == 1:
            return "(.leaf " + " ".join(str(padded[lo + k]) for k in range(8)) + ")"
        return "(.node " + " ".join(build(lo + k * stride, stride // 8) for k in range(8)) + ")"
    return build(0, 64)

def build_name_tree(names):
    assert len(names) == 512
    def build(lo, stride):
        if stride == 1:
            return "(.leaf " + " ".join(names[lo:lo+8]) + ")"
        return "(.node " + " ".join(build(lo + k * stride, stride // 8) for k in range(8)) + ")"
    return build(0, 64)

def emit_grid_tree(prefix, grid_flat, M):
    zero_tuple = tuple([0] * M)
    row_map = {zero_tuple: f"{prefix}_rZero"}
    row_defs = [f"private def {prefix}_rZero : Vec8 ℕ := {mk_vec8_nat(zero_tuple)}"]
    unique_rows = [(f"{prefix}_rZero", zero_tuple)]
    row_names = []
    for u in range(M):
        rt = tuple(grid_flat[u * M : (u + 1) * M])
        if rt not in row_map:
            name = f"{prefix}_r{len(unique_rows)}"
            row_map[rt] = name
            row_defs.append(f"private def {name} : Vec8 ℕ := {mk_vec8_nat(rt)}")
            unique_rows.append((name, rt))
        row_names.append(row_map[rt])
    padded_names = row_names + [f"{prefix}_rZero"] * (512 - M)
    grid_def = f"def {prefix} : Vec8 (Vec8 ℕ) := {build_name_tree(padded_names)}"
    return row_defs, grid_def

# Exact bit-identical Python replica of `dilatedColFast` / `dilatedColConst19960` / `slopeValFast`!
def dilated_col_const19960(M, wPix, off, tLo, tHi, delta):
    if tLo >= tHi:
        return 0
    loSh = tLo - delta
    hiSh = tHi + delta
    if hiSh <= off or loSh >= off + M * wPix:
        return 0
    a = off - delta
    b = off + M * wPix + delta
    cLo = tLo if tLo > a else a
    cHi = tHi if tHi < b else b
    return (cHi - cLo) * 19960 if cHi > cLo else 0

def dilated_col_fast(row, M, wPix, off, tLo, tHi, delta):
    if tLo >= tHi:
        return 0
    loSh = tLo - delta
    hiSh = tHi + delta
    if hiSh <= off or loSh >= off + M * wPix:
        return 0
    vMin = 0 if loSh < off else (loSh - off) // wPix
    vMax = min(M - 1, (hiSh - off) // wPix)
    if vMin > vMax:
        return 0
    rFirst = row[vMin]
    ivs = []
    allZ = True
    allE = True
    for vi in range(vMin, vMax + 1):
        rv = row[vi]
        if rv != 0: allZ = False
        if rv != rFirst: allE = False
        ivs.append((off + vi * wPix - delta, off + (vi + 1) * wPix + delta, rv))
    if allZ:
        return 0
    if allE:
        a = off + vMin * wPix - delta
        b = off + (vMax + 1) * wPix + delta
        cLo = tLo if tLo > a else a
        cHi = tHi if tHi < b else b
        return (cHi - cLo) * rFirst if cHi > cLo else 0
    pts_set = {tLo, tHi}
    for p0, p1, _ in ivs:
        if tLo < p0 < tHi: pts_set.add(p0)
        if tLo < p1 < tHi: pts_set.add(p1)
    pts = sorted(pts_set)
    acc = 0
    for i in range(len(pts) - 1):
        e0, e1 = pts[i], pts[i + 1]
        if e1 > e0:
            mx = 0
            for p0, p1, rv in ivs:
                if p0 <= e0 and e1 <= p1 and rv > mx:
                    mx = rv
            acc += (e1 - e0) * mx
    return acc

def slope_val_fast(use_p1, grid2d, M, B, q, nS, a, b, m):
    smPos = (2 * m + 1 >= nS)
    absSm = (2 * m + 1 - nS) if smPos else (nS - (2 * m + 1))
    wPix = 2 * q * nS
    off = 4 * M * wPix
    y0 = off + (2 * b + 1) * nS
    xC = 2 * a + 1
    ls = 0
    for u in range(M):
        xL = 2 * q * u
        xR = xL + 2 * q
        if xL >= xC:
            dLAbs, dLNeg = xL - xC, False
        else:
            dLAbs, dLNeg = xC - xL, True
        if xR >= xC:
            dRAbs, dRNeg = xR - xC, False
        else:
            dRAbs, dRNeg = xC - xR, True
        yL = y0 + absSm * dLAbs if (smPos != dLNeg) else y0 - absSm * dLAbs
        yR = y0 + absSm * dRAbs if (smPos != dRNeg) else y0 - absSm * dRAbs
        tLo, tHi = (yL, yR) if yL < yR else (yR, yL)
        delta = nS + absSm + max(dLAbs, dRAbs) + 1
        if use_p1 and u < 150:
            ls += dilated_col_const19960(M, wPix, off, tLo, tHi, delta)
        else:
            ls += dilated_col_fast(grid2d[u], M, wPix, off, tLo, tHi, delta)
    den = M * B * (2 * q * absSm)
    pInt = ceil_div(ls * QSCALE, den)
    return pInt * pInt

def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    cert_path = root / "data" / "cert_M400_g2.5.txt"
    cert_bytes = cert_path.read_bytes()
    sha256 = hashlib.sha256(cert_bytes).hexdigest()
    assert sha256 == "71e27ae7284e10aeade753374350c84a93d52c5fd313861b923c2424b1b21bc8"

    lines = [l.strip() for l in cert_bytes.decode("utf-8").splitlines() if l.strip()]
    M, B, r0, d1, K = map(int, lines[0].split())
    assert (M, B, r0, d1, K) == (400, 10000, 150, 19960, 594)

    # Build stage 370 grid (inclusive of 0-based stage 370 = first 371 stages!)
    g370 = [0] * (M * M)
    for r in range(r0):
        for c in range(M):
            g370[r * M + c] = d1
    idx = 1
    for s in range(371):
        cnt = int(lines[idx]); idx += 1
        if cnt > 0:
            nums = list(map(int, lines[idx].split())); idx += 1
            for i in range(cnt):
                g370[nums[2 * i]] = nums[2 * i + 1]

    g370T = [g370[c * M + r] for r in range(M) for c in range(M)]
    g370_2d = [g370[u * M : (u + 1) * M] for u in range(M)]
    g370T_2d = [g370T[u * M : (u + 1) * M] for u in range(M)]

    print("Computing exact 1024-slope H/V chunk sums in Python...")
    chunk_H = []
    chunk_V = []
    for ci in range(32):
        lo = ci * 32
        sH = sum(slope_val_fast(True, g370_2d, 400, 10000, 2, 1024, 742, 729, m) for m in range(lo, lo + 32))
        sV = sum(slope_val_fast(False, g370T_2d, 400, 10000, 2, 1024, 729, 742, m) for m in range(lo, lo + 32))
        chunk_H.append(sH)
        chunk_V.append(sV)
    total_H = sum(chunk_H)
    total_V = sum(chunk_V)
    total_val = total_H + total_V
    print(f"total_H={total_H}, total_V={total_V}, total={total_val}")
    assert total_val == 1684412402000684, f"Mismatch! Got {total_val}"

    out_dir = root / "NoThreeInLine" / "Continuum" / "TightestLeaf"
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Grid370.lean
    rdefs, gdef = emit_grid_tree("g370Tree", g370, M)
    rdefsT, gdefT = emit_grid_tree("g370TreeT", g370T, M)
    grid_lines = [
        "import NoThreeInLine.Continuum.TightestLeafCore",
        "",
        "/-! Lossless `Vec8 (Vec8 ℕ)` embedding of stage-370 grid + pure-kernel transpose & Phase-1 proofs (ZERO `native_decide`). -/",
        "",
        "namespace NoThreeInLine.Continuum",
        "",
    ] + rdefs + ["", gdef, ""] + rdefsT + ["", gdefT, ""] + [
        "def g370Array : Array ℕ := gridTreeToArray 400 g370Tree",
        "def g370ArrayT : Array ℕ := gridTreeToArray 400 g370TreeT",
        "",
        "theorem g370Tree_hasDepth2 : g370Tree.HasDepth 2 :=",
        "  Vec8.hasDepth_of_checkDepth 2 g370Tree rfl",
        "",
        "theorem g370TreeT_hasDepth2 : g370TreeT.HasDepth 2 :=",
        "  Vec8.hasDepth_of_checkDepth 2 g370TreeT rfl",
        "",
        "private theorem g370Tree_row_depth2 (u : ℕ) (hu : u < 400) : (g370Tree.get512 u).HasDepth 2 :=",
        "  Vec8.hasDepth_of_checkDepth 2 _ (Vec8.allIdx400_sound (fun _ r => r.checkDepth 2) g370Tree_hasDepth2 rfl u hu)",
        "",
        "set_option maxHeartbeats 8000000 in",
        "private theorem checkG370Transpose_true :",
        "    g370Tree.allIdx400 (fun u row =>",
        "      row.allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) = true := rfl",
        "",
        "theorem g370Array_isTranspose_pure : IsTranspose 400 g370Array g370ArrayT := by",
        "  unfold g370Array g370ArrayT",
        "  apply isTranspose_gridTreeToArray",
        "  intro u hu v hv",
        "  have hRow := Vec8.allIdx400_sound _ g370Tree_hasDepth2 checkG370Transpose_true u hu",
        "  exact decide_eq_true_eq.mp (Vec8.allIdx400_sound _ (g370Tree_row_depth2 u hu) hRow v hv)",
        "",
        "set_option maxHeartbeats 4000000 in",
        "private theorem checkG370Phase1_true :",
        "    g370Tree.allIdx400 (fun u row =>",
        "      if u < 150 then row.allIdx400 (fun _ val => decide (val = 19960)) else true) = true := rfl",
        "",
        "theorem g370Tree_phase1_pure : ∀ u < 150, ∀ v < 400, gridTreeGet g370Tree u v = 19960 := by",
        "  intro u hu v hv",
        "  have hRow := Vec8.allIdx400_sound _ g370Tree_hasDepth2 checkG370Phase1_true u (by omega)",
        "  dsimp only at hRow",
        "  rw [if_pos hu] at hRow",
        "  exact decide_eq_true_eq.mp (Vec8.allIdx400_sound _ (g370Tree_row_depth2 u (by omega)) hRow v hv)",
        "",
        "end NoThreeInLine.Continuum",
    ]
    (out_dir / "Grid370.lean").write_text("\n".join(grid_lines) + "\n", encoding="utf-8")

    # 2. 32 parallel slope-chunk modules!
    for ci in range(32):
        lo = ci * 32
        code = f"""import NoThreeInLine.Continuum.TightestLeaf.Grid370

/-! Pure-kernel slope chunk `{ci}` (`m ∈ [{lo}, {lo + 32})`) for stage-370 tightest leaf (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 40000000 in
theorem g370_chunkH_{ci}_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 5 {lo} = {chunk_H[ci]} := rfl

set_option maxHeartbeats 40000000 in
theorem g370_chunkV_{ci}_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 5 {lo} = {chunk_V[ci]} := rfl

end NoThreeInLine.Continuum
"""
        (out_dir / f"Chunk{ci}.lean").write_text(code, encoding="utf-8")

    # 3. Master CertM400PureTightestLeaf.lean
    imports = "\n".join(f"import NoThreeInLine.Continuum.TightestLeaf.Chunk{ci}" for ci in range(32))
    rwH = ", ".join(f"g370_chunkH_{ci}_eq" for ci in range(32))
    rwV = ", ".join(f"g370_chunkV_{ci}_eq" for ci in range(32))
    master = f"""{imports}
import NoThreeInLine.Continuum.Phase1Analytic
import NoThreeInLine.Continuum.CertM400PureDirCap
import NoThreeInLine.Closure.MainTheorem

/-!
# 100% Pure-Kernel Globally Tightest Leaf & Pure `AdmissibleContinuumSchedule` (ZERO `native_decide`)

**ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry`!**
Combines all 32 parallel pure-kernel slope chunks (`m = 0..1023`, `H + V = 1684412402000684`)
on the stage-370 grid `g370Tree` (`q = 2, nS = 1024`, dyadic subcell `(742, 729)`) and bridges
directly to real-analytic Radon subcriticality `alphaRho < 1 - certEps0`, constructing
**`certM400SchedulePure : AdmissibleContinuumSchedule`** with ZERO `native_decide` anywhere in its
entire transitive dependency cone!
-/

namespace NoThreeInLine.Continuum

open NoThreeInLine NoThreeInLineCert NoThreeInLine.Closure

noncomputable def rhoTildeStage370Tree (p : ℝ × ℝ) : ℝ :=
  ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * gridDensity 400 10000 g370Array p

private theorem slopeBinSumFast_H_1024_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 10 0 = {total_H} := by
  have hUnfold : ∀ (useP1 : Bool) (g : Vec8 (Vec8 ℕ)) (a b : ℕ),
      slopeBinSumFast useP1 g 10000 2 1024 a b 10 0 =
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 0 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 32) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 64 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 96)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 128 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 160) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 192 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 224))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 256 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 288) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 320 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 352)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 384 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 416) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 448 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 480)))) +
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 512 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 544) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 576 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 608)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 640 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 672) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 704 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 736))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 768 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 800) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 832 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 864)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 896 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 928) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 960 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 992)))) :=
    fun _ _ _ _ => rfl
  rw [hUnfold, {rwH}]

private theorem slopeBinSumFast_V_1024_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 10 0 = {total_V} := by
  have hUnfold : ∀ (useP1 : Bool) (g : Vec8 (Vec8 ℕ)) (a b : ℕ),
      slopeBinSumFast useP1 g 10000 2 1024 a b 10 0 =
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 0 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 32) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 64 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 96)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 128 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 160) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 192 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 224))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 256 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 288) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 320 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 352)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 384 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 416) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 448 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 480)))) +
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 512 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 544) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 576 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 608)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 640 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 672) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 704 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 736))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 768 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 800) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 832 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 864)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 896 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 928) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 960 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 992)))) :=
    fun _ _ _ _ => rfl
  rw [hUnfold, {rwV}]

/-- **Globally Tightest Quadtree Leaf — 100% PURE KERNEL (ZERO `native_decide`, ZERO `Lean.ofReduceBool`)!** -/
theorem certM400_tightest_leaf_subcritical_pure :
    ∀ {{x y : ℝ}}, InRealDyadicBox 400 2 742 729 x y →
      alphaRho rhoTildeStage370Tree x y < 1 - certEps0 := by
  intro x y hBox
  have hSum : slopeBinSumFast true g370Tree 10000 2 1024 742 729 10 0 +
      slopeBinSumFast false g370TreeT 10000 2 1024 729 742 10 0 ≤ 1684412402000684 := by
    rw [slopeBinSumFast_H_1024_eq, slopeBinSumFast_V_1024_eq]
  exact alphaRho_scaled_lt_one_sub_certEps0_of_fastLeaf
    g370Tree g370TreeT g370Tree_hasDepth2 g370TreeT_hasDepth2
    g370Array_isTranspose_pure g370Tree_phase1_pure
    (by omega) (by omega) hSum tightest_leaf_M400_kernel_verified hBox

/-- **100% Pure-Kernel `AdmissibleContinuumSchedule` (`certM400SchedulePure`)**:
    Replaces `certM400Schedule` with ZERO `native_decide` and ZERO `Lean.ofReduceBool`! -/
noncomputable def certM400SchedulePure : AdmissibleContinuumSchedule where
  ρ_final := rhoTildeM400Tree
  ρ_phase1 := fun j p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
    phase1Density ((19960 : ℝ) / 10000) ((j : ℝ) * (((150 : ℝ) / 400) / 10000)) p
  ρ_tightest := rhoTildeStage370Tree
  mass := certMass
  eps0 := certEps0
  epsDir := certEpsDir
  hEps0 := by unfold certEps0; norm_num
  hEpsDir := by unfold certEpsDir; norm_num
  hMassPos := by unfold certMass; norm_num
  hMassEq := certM400_total_mass_pure.1
  hDirCap := certM400_all_directions_pure
  hPhase1Subcrit := fun _ hj1 hjK _ _ hx0 hx1 hyLo hyHi =>
    (phase1_M400_complete hj1 hjK hx0 hx1 hyLo hyHi).2
  hTightestSubcrit := fun _ _ hBox =>
    certM400_tightest_leaf_subcritical_pure (by
      unfold InRealDyadicBox
      norm_num at hBox ⊢
      exact hBox)

end NoThreeInLine.Continuum
"""
    (root / "NoThreeInLine" / "Continuum" / "CertM400PureTightestLeaf.lean").write_text(master, encoding="utf-8")
    print("Generated TightestLeaf/Grid370.lean + Chunk0..31.lean + CertM400PureTightestLeaf.lean!")

if __name__ == "__main__":
    main()
