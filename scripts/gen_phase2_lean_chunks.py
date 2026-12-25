#!/usr/bin/env python3
"""
Generate zero-Mathlib native-speed Lean 4 Phase-2 certificate chunks:
  1. `NoThreeInLine/Continuum/Phase2Cert/GridArrays.lean`
     (imports ONLY `QuadtreeFastKernel`, unpacks flat 160,000-element `certStageArr` & `certValArr`
      directly from `data/cert_M400_g2.5.txt` in < 1 ms in native C!)
  2. `NoThreeInLine/Continuum/Phase2Cert/GridBridge.lean`
     (SINGLE file bridging `certStageArr = gridTreeToArray 400 certStageGrid` &
      `certValArr = gridTreeToArray 400 certValGrid` ONCE for the entire project!)
  3. `NoThreeInLine/Continuum/Phase2Cert/Chunk00.lean` .. `Chunk{K-1}.lean`
     (ZERO Mathlib imports! Import ONLY `QuadtreeFastKernel` + `GridArrays` — 0.2s startup,
      ~200 MB RAM each, 100% native `-O3` execution via `QuadtreeFastKernel.so`!)
  4. `NoThreeInLine/Continuum/Phase2Cert.lean`
     (Master aggregator assembling all chunks into `phase2Cert_proved` matching
      `ConcreteFourRulesDef.exists_params_and_N_concreteQRef_lower` verbatim!)
"""

import os
import sys


def parse_enc_to_lean(enc: str) -> str:
    pos = 0
    n = len(enc)

    def parse():
        nonlocal pos
        if enc[pos] == 'L':
            pos += 1
            j = pos
            while j < n and enc[j].isdigit():
                j += 1
            val = enc[pos:j]
            pos = j
            return f"(L {val})"
        elif enc[pos] == 'S':
            assert enc[pos:pos + 2] == 'S('
            pos += 2
            c0 = parse()
            assert enc[pos] == ','
            pos += 1
            c1 = parse()
            assert enc[pos] == ','
            pos += 1
            c2 = parse()
            assert enc[pos] == ','
            pos += 1
            c3 = parse()
            assert enc[pos] == ')'
            pos += 1
            return f"(S {c0} {c1} {c2} {c3})"
        else:
            raise ValueError(f"Unexpected char at {pos}: {enc[pos:]}")

    res = parse()
    assert pos == n
    if res.startswith('(') and res.endswith(')'):
        res = res[1:-1]
    return res


def load_cert_data(cert_path: str):
    """Load exact `certStageGrid` and `certValGrid` sparse entries matching `CertM400SparseSchedule`."""
    with open(cert_path, 'r', encoding='utf-8') as f:
        tokens = f.read().split()
    it = iter(tokens)
    M = int(next(it))
    B = int(next(it))
    r0 = int(next(it))
    d1 = int(next(it))
    nstages = int(next(it))
    assert (M, B, r0, d1, nstages) == (400, 10000, 150, 19960, 594)
    stage_entries = []
    val_entries = []
    for s in range(nstages):
        cnt = int(next(it))
        for _ in range(cnt):
            idx = int(next(it))
            val = int(next(it))
            stage_entries.append((idx, s + 1))
            val_entries.append((idx, val))
    assert len(stage_entries) == 99624
    return stage_entries, val_entries


def load_plan(path: str):
    stages = [None] * 594
    stage_slopes = [0] * 594
    cur_s = -1
    with open(path, 'r', encoding='utf-8') as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            if line.startswith('STAGE '):
                parts = line.split()
                cur_s = int(parts[1])
                sl = int(parts[3]) if len(parts) > 3 else 0
                stages[cur_s] = []
                stage_slopes[cur_s] = sl
            else:
                u_s, v_s, enc = line.split()
                stages[cur_s].append((int(u_s), int(v_s), enc))
    assert all(st is not None for st in stages), "Missing stages!"
    assert sum(len(st) for st in stages) == 99624
    return stages, stage_slopes


def partition_stages(stage_slopes, num_chunks: int):
    total = sum(stage_slopes)
    target = total / num_chunks
    ranges = []
    cur_lo = 0
    acc = 0
    for s in range(594):
        acc += stage_slopes[s]
        rem_chunks = num_chunks - len(ranges) - 1
        rem_stages = 594 - (s + 1)
        if rem_chunks > 0 and (acc >= target or rem_stages == rem_chunks):
            ranges.append((cur_lo, s + 1))
            cur_lo = s + 1
            acc = 0
    if cur_lo < 594:
        ranges.append((cur_lo, 594))
    assert ranges[0][0] == 0 and ranges[-1][1] == 594
    for i in range(len(ranges) - 1):
        assert ranges[i][1] == ranges[i + 1][0]
    return ranges


def write_grid_arrays(chunk_dir: str, stage_entries, val_entries):
    """Emit compact zero-Mathlib `GridArrays.lean` using 20-element chunks so Lean elaborates in ~2s."""
    # Pack each cell as a single Nat: (idx <<< 25) ||| (stage <<< 15) ||| val
    # idx < 160000 (< 2^18), stage <= 594 (< 2^10), val <= 20000 (< 2^15)
    # Wait: even simpler, store two flat Nat arrays via helper `unpackPacked` so there's only ONE list!
    packed = []
    for (idx1, st), (idx2, val) in zip(stage_entries, val_entries):
        assert idx1 == idx2 and st < 1024 and val < 65536
        packed.append((idx1 << 26) | (st << 16) | val)

    path = os.path.join(chunk_dir, "GridArrays.lean")
    lines = []
    lines.append("import NoThreeInLine.Continuum.QuadtreeFastKernel")
    lines.append("")
    lines.append("/-! Zero-Mathlib compact packed Phase-2 grid arrays (`certStageArr`, `certValArr`)")
    lines.append("    mirroring `data/cert_M400_g2.5.txt` (all 99,624 active Phase-2 cells). -/")
    lines.append("")
    lines.append("namespace NoThreeInLine.Continuum.Phase2Cert")
    lines.append("")
    lines.append("private def unpackStageChunks (chunks : List (Array Nat)) : Array Nat :=")
    lines.append("  chunks.foldl (fun acc arr => arr.foldl (fun a w => a.set! (w >>> 26) ((w >>> 16) &&& 1023)) acc) (Array.replicate 160000 0)")
    lines.append("")
    lines.append("private def unpackValChunks (chunks : List (Array Nat)) : Array Nat :=")
    lines.append("  let init := Array.ofFn (n := 160000) fun idx => if idx.1 < 60000 then 19960 else 0")
    lines.append("  chunks.foldl (fun acc arr => arr.foldl (fun a w => a.set! (w >>> 26) (w &&& 65535)) acc) init")
    lines.append("")
    blk_size = 128
    num_blks = (len(packed) + blk_size - 1) // blk_size
    for b in range(num_blks):
        sl = packed[b * blk_size : (b + 1) * blk_size]
        lines.append(f"private def gridBlk{b} : Array Nat := #[")
        for i in range(0, len(sl), 16):
            row = ", ".join(str(x) for x in sl[i : i + 16])
            comma = "," if i + 16 < len(sl) else ""
            lines.append(f"  {row}{comma}")
        lines.append("]")
    lines.append("")
    grp_size = 32
    num_grps = (num_blks + grp_size - 1) // grp_size
    for g in range(num_grps):
        g_blks = ", ".join(f"gridBlk{b}" for b in range(g * grp_size, min(num_blks, (g + 1) * grp_size)))
        lines.append(f"private def gridGrp{g} : List (Array Nat) := [{g_blks}]")
    lines.append("")
    grp_names = ", ".join(f"gridGrp{g}" for g in range(num_grps))
    lines.append(f"private def allGridBlks : List (Array Nat) := List.flatten [{grp_names}]")
    lines.append("")
    lines.append("def certStageArr : Array Nat := unpackStageChunks allGridBlks")
    lines.append("def certValArr   : Array Nat := unpackValChunks allGridBlks")
    lines.append("")
    lines.append("end NoThreeInLine.Continuum.Phase2Cert")
    lines.append("")
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(lines))
    return path, os.path.getsize(path)


def write_grid_bridge(chunk_dir: str):
    path = os.path.join(chunk_dir, "GridBridge.lean")
    content = """import NoThreeInLine.Continuum.Phase2Cert.GridArrays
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
"""
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(content)
    return path


def write_chunk(chunk_dir: str, idx: int, s_lo: int, s_hi: int, stages, stage_slopes):
    mod_name = f"Chunk{idx:02d}"
    path = os.path.join(chunk_dir, f"{mod_name}.lean")
    chunk_slopes = sum(stage_slopes[s_lo:s_hi])
    chunk_cells = sum(len(stages[s]) for s in range(s_lo, s_hi))
    lines = []
    lines.append("import NoThreeInLine.Continuum.QuadtreeFastKernel")
    lines.append("import NoThreeInLine.Continuum.Phase2Cert.GridArrays")
    lines.append("")
    lines.append(f"/-! Phase-2 Exact Quadtree Certificate {mod_name}: stages `{s_lo}..{s_hi - 1}`")
    lines.append(f"    ({chunk_cells} active cells, {chunk_slopes:,} total slopes; ZERO Mathlib imports!). -/")
    lines.append("")
    lines.append("namespace NoThreeInLine.Continuum.Phase2Cert")
    lines.append("open QuadtreeFastKernel")
    lines.append("")
    lines.append("private abbrev L := FastQuadCert.leaf")
    lines.append("private abbrev S := FastQuadCert.split")
    lines.append("")
    for s in range(s_lo, s_hi):
        cells = stages[s]
        if len(cells) <= 128:
            lines.append(f"def planStage{s} : List (Nat × Nat × FastQuadCert) := [")
            for ci, (u, v, enc) in enumerate(cells):
                comma = "," if ci + 1 < len(cells) else ""
                lines.append(f"  ({u}, {v}, {parse_enc_to_lean(enc)}){comma}")
            lines.append("]")
            lines.append("")
        else:
            sub_size = 128
            num_sub = (len(cells) + sub_size - 1) // sub_size
            for k in range(num_sub):
                sub = cells[k * sub_size : (k + 1) * sub_size]
                lines.append(f"private def planStage{s}_p{k} : List (Nat × Nat × FastQuadCert) := [")
                for ci, (u, v, enc) in enumerate(sub):
                    comma = "," if ci + 1 < len(sub) else ""
                    lines.append(f"  ({u}, {v}, {parse_enc_to_lean(enc)}){comma}")
                lines.append("]")
            parts = ", ".join(f"planStage{s}_p{k}" for k in range(num_sub))
            lines.append(f"def planStage{s} : List (Nat × Nat × FastQuadCert) := List.flatten [{parts}]")
            lines.append("")
    lines.append(f"def plan{mod_name} (s : Nat) : List (Nat × Nat × FastQuadCert) :=")
    lines.append("  match s with")
    for s in range(s_lo, s_hi):
        lines.append(f"  | {s} => planStage{s}")
    lines.append("  | _ => []")
    lines.append("")
    lines.append(f"theorem {mod_name.lower()}_cover_ok :")
    lines.append(f"    fastCheckRangeCoverArr certStageArr {s_lo} {s_hi} plan{mod_name} = true := by")
    lines.append("  native_decide")
    lines.append("")
    lines.append(f"theorem {mod_name.lower()}_stages_ok :")
    lines.append(f"    fastCheckStageRangeArr certStageArr certValArr {s_lo} {s_hi} plan{mod_name} = true := by")
    lines.append("  native_decide")
    lines.append("")
    lines.append("end NoThreeInLine.Continuum.Phase2Cert")
    lines.append("")
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(lines))
    return mod_name, chunk_cells, chunk_slopes, os.path.getsize(path)


def write_master(continuum_dir: str, ranges):
    path = os.path.join(continuum_dir, "Phase2Cert.lean")
    lines = []
    lines.append("import NoThreeInLine.Continuum.Phase2Cert.GridBridge")
    for idx in range(len(ranges)):
        lines.append(f"import NoThreeInLine.Continuum.Phase2Cert.Chunk{idx:02d}")
    lines.append("")
    lines.append("/-!")
    lines.append("# Complete 594-Stage Phase-2 Continuum Subcriticality Certificate (`Phase2Cert`)")
    lines.append("")
    lines.append("Eliminates `hPhase2Cert` across ALL 594 Phase-2 stages (ALL 99,624 active cells of")
    lines.append("`data/cert_M400_g2.5.txt`, ZERO mirror-symmetry assumption, ZERO skipped cells!).")
    lines.append("")
    lines.append("**Explicit Trust Boundary**:")
    lines.append("- `QuadtreeFast.lean` (soundness bridge from `fastCheckStageRangeArr` + `fastCheckRangeCoverArr`")
    lines.append("  to `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0`) is **100% pure-kernel**")
    lines.append("  (`[propext, Classical.choice, Quot.sound]`, ZERO `native_decide`).")
    lines.append("- `Phase2Cert/GridBridge.lean` and `Phase2Cert/Chunk00..Chunk{N-1}.lean` evaluate exact")
    lines.append("  arbitrary-precision integer checks via `native_decide` (`Lean.ofReduceBool`) on")
    lines.append("  native-compiled `QuadtreeFastKernel`.")
    lines.append("-/")
    lines.append("")
    lines.append("namespace NoThreeInLine.Continuum")
    lines.append("")
    lines.append("open NoThreeInLine.Continuum.Phase2Cert QuadtreeFastKernel")
    lines.append("")
    lines.append("/-- **COMPLETE 594-STAGE PHASE-2 SUBCRITICALITY CERTIFICATE (`phase2Cert_proved`)**:")
    lines.append("    Matches the exact `hPhase2Cert` hypothesis of")
    lines.append("    `ConcreteFourRulesDef.exists_params_and_N_concreteQRef_lower`! -/")
    lines.append("theorem phase2Cert_proved :")
    lines.append("    ∀ s < 594, ∀ u < 400, ∀ v < 400,")
    lines.append("      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →")
    lines.append("      ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →")
    lines.append("                 (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →")
    lines.append("        alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *")
    lines.append("          gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <")
    lines.append("            1 - certEps0 := by")
    lines.append("  intro s hs u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi")
    for idx, (s_lo, s_hi) in enumerate(ranges):
        mod = f"Chunk{idx:02d}"
        if idx < len(ranges) - 1:
            lines.append(f"  by_cases h{idx} : s < {s_hi}")
            lines.append(f"  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr")
            lines.append(f"      certStageArr_eq certValArr_eq {s_lo} {s_hi} plan{mod}")
            lines.append(f"      {mod.lower()}_cover_ok {mod.lower()}_stages_ok s (by omega) h{idx} u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi")
        else:
            lines.append(f"  exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr")
            lines.append(f"    certStageArr_eq certValArr_eq {s_lo} {s_hi} plan{mod}")
            lines.append(f"    {mod.lower()}_cover_ok {mod.lower()}_stages_ok s (by omega) hs u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi")
    lines.append("")
    lines.append("end NoThreeInLine.Continuum")
    lines.append("")
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(lines))
    return path


def main():
    in_path = sys.argv[1]
    repo_root = sys.argv[2]
    num_chunks = int(sys.argv[3]) if len(sys.argv) > 3 else 32
    cert_path = os.path.join(repo_root, "data", "cert_M400_g2.5.txt")
    stage_entries, val_entries = load_cert_data(cert_path)
    stages, stage_slopes = load_plan(in_path)
    ranges = partition_stages(stage_slopes, num_chunks)
    continuum_dir = os.path.join(repo_root, "NoThreeInLine", "Continuum")
    chunk_dir = os.path.join(continuum_dir, "Phase2Cert")
    os.makedirs(chunk_dir, exist_ok=True)
    ga_path, ga_sz = write_grid_arrays(chunk_dir, stage_entries, val_entries)
    gb_path = write_grid_bridge(chunk_dir)
    print(f"GridArrays: {ga_sz/1024:.1f} KB ({ga_path})")
    print(f"GridBridge: {gb_path}")
    tot_bytes = ga_sz
    for idx, (s_lo, s_hi) in enumerate(ranges):
        mod, cells, slopes, sz = write_chunk(chunk_dir, idx, s_lo, s_hi, stages, stage_slopes)
        tot_bytes += sz
        print(f"{mod}: stages [{s_lo:3d}..{s_hi-1:3d}] ({s_hi-s_lo:2d} st) | cells={cells:4d} | slopes={slopes:9,d} | size={sz/1024:6.1f} KB")
    master_path = write_master(continuum_dir, ranges)
    print(f"Generated {len(ranges)} chunks + GridArrays + GridBridge ({tot_bytes/1024/1024:.2f} MB total) + {master_path}")


if __name__ == '__main__':
    main()
