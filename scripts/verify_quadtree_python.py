#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Exact Arbitrary-Precision Integer Verifier
for `data/cert_M400_g2.5.txt` (zero third-party dependencies, zero floats).

Mirrors `NoThreeInLine/Cert/Basic.lean` (`exactDilatedColIntegral`,
`exactSubcellSupAlphaInt`, `checkMassAndRC`, `checkDirectionalCapacities`,
`checkPhase1ThinSlice`) and `NoThreeInLine/Cert/Main.lean` bit-for-bit.

Usage:
  python scripts/verify_quadtree_python.py                 # audit mode (default):
      verifies Check 1 (Mass > 3/2), Check 2 (Row/Col < 2), Check 2b (All Primitive
      Directions < 2), Check 3 (Phase-1 Thin-Slice K1=10000), the globally tightest
      Phase-2 leaf at 0-based stage 370 (371st batch) AND batch-370 value, and ALL 6
      quadtree depth audit cells on the final grid (Table 3 of the manuscript).
  python scripts/verify_quadtree_python.py --full          # full 594-stage traversal
      across all 99,624 active cells / 283,803 dyadic leaves (pure Python; slow
      compared to compiled 32-core `lake exe verify_cert`, optional `--workers N`).
  python scripts/verify_quadtree_python.py --stages S0 S1  # verify stage range [S0, S1).
"""

from __future__ import annotations

import argparse
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from typing import List, Sequence, Tuple

PI2_LO_NUM = 98696044
PI2_LO_DEN = 10000000
Q_SCALE = 1000000
K1_PHASE1 = 10000

LEVELS: Tuple[Tuple[int, int], ...] = (
    (1, 512),
    (2, 1024),
    (4, 2048),
    (4, 4096),
    (8, 8192),
    (16, 16384),
)

# Exact 6-depth audit points on rFinal (Table 3 & NoThreeInLine/Cert/Main.lean)
FINAL_AUDIT_PTS: Tuple[Tuple[int, int, int, int, int], ...] = (
    (1, 512, 200, 200, 1741014401343354),
    (2, 1024, 742, 729, 2591454651605504),
    (4, 2048, 1590, 800, 3143622650024597),
    (4, 4096, 1595, 799, 6126683846155701),
    (8, 8192, 3190, 1600, 12217034243638770),
    (16, 16384, 6380, 3200, 24398170587563249),
)

TIGHTEST_STAGE_0BASED = 370  # after adding 371 of the 594 batches
TIGHTEST_Q = 2
TIGHTEST_NS = 1024
TIGHTEST_A = 742
TIGHTEST_B = 729
TIGHTEST_EXPECTED_AFTER_371 = 1684412402000684
TIGHTEST_EXPECTED_AFTER_370 = 1650742624964232


def ceil_div(n: int, d: int) -> int:
    return (n + d - 1) // d


def load_certificate(path: pathlib.Path) -> Tuple[int, int, int, int, List[List[Tuple[int, int]]]]:
    lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    hdr = [int(tok) for tok in lines[0].split()]
    M, B, r0, d1, K = hdr[0], hdr[1], hdr[2], hdr[3], hdr[4]
    stages: List[List[Tuple[int, int]]] = []
    idx = 1
    for _ in range(K):
        cnt = int(lines[idx])
        idx += 1
        if cnt == 0:
            stages.append([])
        else:
            nums = [int(tok) for tok in lines[idx].split()]
            idx += 1
            if len(nums) != 2 * cnt:
                raise ValueError(f"Expected {2 * cnt} ints, got {len(nums)}")
            stages.append([(nums[2 * i], nums[2 * i + 1]) for i in range(cnt)])
    return M, B, r0, d1, stages


def transpose_flat(grid: Sequence[int], M: int) -> List[int]:
    gT = [0] * (M * M)
    for r in range(M):
        base = r * M
        for c in range(M):
            gT[c * M + r] = grid[base + c]
    return gT


def check_mass_and_rc(grid: Sequence[int], M: int, B: int) -> Tuple[bool, int, int]:
    total_sum = 0
    max_rc = 0
    for r in range(M):
        rs = 0
        base = r * M
        for c in range(M):
            v = grid[base + c]
            rs += v
            total_sum += v
        if rs > max_rc:
            max_rc = rs
    for c in range(M):
        cs = 0
        for r in range(M):
            cs += grid[r * M + c]
        if cs > max_rc:
            max_rc = cs
    ok = (2 * total_sum > 3 * M * M * B) and (max_rc < 2 * M * B)
    return ok, total_sum, max_rc


def check_directional_capacities(
    grid: Sequence[int], gridT: Sequence[int], M: int, B: int
) -> Tuple[bool, int, int, int, int]:
    max_cell = max(grid)
    max_diag = 0
    for g in (grid, gridT):
        for k in range(-M, M + 1):
            s = 0
            for u in range(M):
                v = k + u
                if 0 <= v < M:
                    s += g[v * M + u]
            if s > max_diag:
                max_diag = s
        for k in range(0, 2 * M + 1):
            s = 0
            for u in range(M):
                v = k - u - 1
                if 0 <= v < M:
                    s += g[v * M + u]
            if s > max_diag:
                max_diag = s

    def half_max(g: Sequence[int]) -> int:
        best = 0
        for k in range(-M, 2 * M + 1):
            s = 0
            for u in range(M):
                v = (k + u) // 2
                if 0 <= v < M:
                    s += g[v * M + u]
            if s > best:
                best = s
        for k in range(0, 3 * M + 1):
            s = 0
            for u in range(M):
                v = (k - u - 1) // 2
                if 0 <= v < M:
                    s += g[v * M + u]
            if s > best:
                best = s
        return best

    max_half_h = half_max(grid)
    max_half_v = half_max(gridT)
    ok = (
        (max_diag < 2 * M * B)
        and (max_half_h < 4 * M * B)
        and (max_half_v < 4 * M * B)
        and (max_cell < 6 * B)
    )
    return ok, max_cell, max_diag, max_half_h, max_half_v


def check_phase1_thin_slice(M: int, B: int, r0: int, d1_int: int) -> bool:
    return (
        6 * PI2_LO_DEN * d1_int * d1_int * r0 * (K1_PHASE1 + 13)
        < PI2_LO_NUM * B * B * M * K1_PHASE1
    )


def exact_dilated_col_integral(
    grid: Sequence[int], row_off: int, M: int, w_pix: int, t_lo: int, t_hi: int, delta: int
) -> int:
    lo_sh = t_lo - delta
    hi_sh = t_hi + delta
    if hi_sh <= 0 or lo_sh >= M * w_pix:
        return 0
    v_min = 0 if lo_sh < 0 else lo_sh // w_pix
    v_max_raw = hi_sh // w_pix
    if v_max_raw < 0:
        return 0
    v_max = M - 1 if v_max_raw >= M else v_max_raw
    if v_min > v_max:
        return 0

    r_first = grid[row_off + v_min]
    all_eq = True
    any_nz = r_first > 0
    for vi in range(v_min + 1, v_max + 1):
        rv = grid[row_off + vi]
        if rv != r_first:
            all_eq = False
        if rv > 0:
            any_nz = True
    if not any_nz:
        return 0
    if all_eq:
        a = v_min * w_pix - delta
        b = (v_max + 1) * w_pix + delta
        c_lo = t_lo if t_lo > a else a
        c_hi = t_hi if t_hi < b else b
        return (c_hi - c_lo) * r_first if c_hi > c_lo else 0

    pts = [t_lo, t_hi]
    for vi in range(v_min, v_max + 1):
        p0 = vi * w_pix - delta
        p1 = (vi + 1) * w_pix + delta
        if t_lo < p0 < t_hi:
            pts.append(p0)
        if t_lo < p1 < t_hi:
            pts.append(p1)
    pts.sort()

    total = 0
    for i in range(len(pts) - 1):
        e0 = pts[i]
        e1 = pts[i + 1]
        if e1 > e0:
            mx = 0
            for vi in range(v_min, v_max + 1):
                p0 = vi * w_pix - delta
                p1 = (vi + 1) * w_pix + delta
                if p0 <= e0 and e1 <= p1:
                    rv = grid[row_off + vi]
                    if rv > mx:
                        mx = rv
            total += (e1 - e0) * mx
    return total


def exact_subcell_sup_alpha_int(
    grid: Sequence[int], gridT: Sequence[int], M: int, B: int, q: int, nS: int, a: int, b: int
) -> int:
    w_pix = 2 * q * nS
    two_q = 2 * q
    mb_2q = M * B * two_q
    a_sub = 0

    # Orientation H
    y0_h = (2 * b + 1) * nS
    a2p1 = 2 * a + 1
    for m in range(nS):
        sm = 2 * m + 1 - nS
        abs_sm = -sm if sm < 0 else sm
        den = mb_2q * abs_sm
        line_sum = 0
        for u in range(M):
            d_l = two_q * u - a2p1
            d_r = d_l + two_q
            y_l = y0_h + sm * d_l
            y_r = y0_h + sm * d_r
            if y_l < y_r:
                t_lo, t_hi = y_l, y_r
            else:
                t_lo, t_hi = y_r, y_l
            al = -d_l if d_l < 0 else d_l
            ar = -d_r if d_r < 0 else d_r
            d_max = al if al > ar else ar
            delta = nS + abs_sm + d_max + 1
            line_sum += exact_dilated_col_integral(grid, u * M, M, w_pix, t_lo, t_hi, delta)
        p_int = ceil_div(line_sum * Q_SCALE, den)
        a_sub += p_int * p_int

    # Orientation V
    y0_v = (2 * a + 1) * nS
    b2p1 = 2 * b + 1
    for m in range(nS):
        sm = 2 * m + 1 - nS
        abs_sm = -sm if sm < 0 else sm
        den = mb_2q * abs_sm
        line_sum = 0
        for u in range(M):
            d_l = two_q * u - b2p1
            d_r = d_l + two_q
            y_l = y0_v + sm * d_l
            y_r = y0_v + sm * d_r
            if y_l < y_r:
                t_lo, t_hi = y_l, y_r
            else:
                t_lo, t_hi = y_r, y_l
            al = -d_l if d_l < 0 else d_l
            ar = -d_r if d_r < 0 else d_r
            d_max = al if al > ar else ar
            delta = nS + abs_sm + d_max + 1
            line_sum += exact_dilated_col_integral(gridT, u * M, M, w_pix, t_lo, t_hi, delta)
        p_int = ceil_div(line_sum * Q_SCALE, den)
        a_sub += p_int * p_int

    return a_sub


def check_alpha_strict_lt1(a_val: int, nS: int) -> bool:
    return 6 * PI2_LO_DEN * a_val < PI2_LO_NUM * nS * Q_SCALE * Q_SCALE


def verify_cell_adaptive(
    grid: Sequence[int], gridT: Sequence[int], M: int, B: int, r0: int, c0: int
) -> Tuple[bool, List[int], int, int, int, int, int]:
    cur = [(r0, c0)]
    counts = [0] * len(LEVELS)
    worst_num = 0
    worst_den = 1
    worst_a = 0
    worst_ns = 1
    worst_q = 1
    worst_ca = 0
    worst_cb = 0
    failed = 0

    for li, (q, nS) in enumerate(LEVELS):
        if not cur:
            break
        rhs = PI2_LO_NUM * nS * Q_SCALE * Q_SCALE
        nxt: List[Tuple[int, int]] = []
        for a, b in cur:
            a_val = exact_subcell_sup_alpha_int(grid, gridT, M, B, q, nS, a, b)
            lhs = 6 * PI2_LO_DEN * a_val
            if lhs < rhs:
                counts[li] += 1
                if lhs * worst_den > worst_num * rhs:
                    worst_num, worst_den = lhs, rhs
                    worst_a, worst_ns, worst_q, worst_ca, worst_cb = a_val, nS, q, a, b
            else:
                if li + 1 < len(LEVELS):
                    mult = LEVELS[li + 1][0] // q
                    for da in range(mult):
                        for db in range(mult):
                            nxt.append((a * mult + da, b * mult + db))
                else:
                    failed += 1
                    if lhs * worst_den > worst_num * rhs:
                        worst_num, worst_den = lhs, rhs
                        worst_a, worst_ns, worst_q, worst_ca, worst_cb = a_val, nS, q, a, b
        cur = nxt

    return failed == 0, counts, worst_a, worst_ns, worst_q, worst_ca, worst_cb


def _verify_cell_chunk(args: Tuple[Sequence[int], Sequence[int], int, int, List[int]]):
    grid, gridT, M, B, flats = args
    f_cnt = 0
    l_cnt = [0] * len(LEVELS)
    w_num, w_den = 0, 1
    w_a, w_ns, w_q, w_ca, w_cb = 0, 1, 1, 0, 0
    for flat in flats:
        ok, cts, wa, wns, wq, ca, cb = verify_cell_adaptive(grid, gridT, M, B, flat // M, flat % M)
        if not ok:
            f_cnt += 1
        for i in range(len(LEVELS)):
            l_cnt[i] += cts[i]
        lhs = 6 * PI2_LO_DEN * wa
        rhs = PI2_LO_NUM * wns * Q_SCALE * Q_SCALE
        if lhs * w_den > w_num * rhs:
            w_num, w_den = lhs, rhs
            w_a, w_ns, w_q, w_ca, w_cb = wa, wns, wq, ca, cb
    return f_cnt, l_cnt, w_a, w_ns, w_q, w_ca, w_cb, len(flats)


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-float pure-Python quadtree verifier")
    parser.add_argument(
        "--cert",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent / "data" / "cert_M400_g2.5.txt",
        help="Path to cert_M400_g2.5.txt",
    )
    parser.add_argument(
        "--full",
        action="store_true",
        help="Traverse all 594 Phase-2 stages (99,624 active cells, 283,803 leaves)",
    )
    parser.add_argument(
        "--stages",
        nargs=2,
        type=int,
        metavar=("S0", "S1"),
        help="Verify specific 0-based Phase-2 stage range [S0, S1)",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=1,
        help="Worker processes for --full / --stages mode (default: 1)",
    )
    args = parser.parse_args()

    t0 = time.monotonic()
    M, B, r0, d1, stages = load_certificate(args.cert)
    K = len(stages)
    print(f"=== PURE-PYTHON ZERO-FLOAT EXACT INTEGER VERIFIER ({args.cert.name}) ===")
    print(f"  Loaded: M={M}, B={B}, r0={r0}, d1={d1}/{B}, K={K} stages")

    # Build Phase-1 initial grid, stage 369/370 snapshots, and final grid
    r_cur = [0] * (M * M)
    for r in range(r0):
        base = r * M
        for c in range(M):
            r_cur[base + c] = d1

    s_last = [-1] * (M * M)
    snap_after_370: List[int] | None = None
    snap_after_371: List[int] | None = None

    for s, batch in enumerate(stages):
        for flat, iv in batch:
            if iv > 0:
                r_cur[flat] += iv
                s_last[flat] = s
        if s == TIGHTEST_STAGE_0BASED - 1:
            snap_after_370 = r_cur.copy()
        elif s == TIGHTEST_STAGE_0BASED:
            snap_after_371 = r_cur.copy()

    r_final = r_cur
    r_final_t = transpose_flat(r_final, M)

    mass_rc_ok, total_sum, max_rc = check_mass_and_rc(r_final, M, B)
    dir_ok, max_cell, max_diag, max_half_h, max_half_v = check_directional_capacities(
        r_final, r_final_t, M, B
    )
    p1_ok = check_phase1_thin_slice(M, B, r0, d1)

    print(f"  [PY CHECK 1 (MASS > 3/2)] 2*sum(R)={2 * total_sum} vs 3*M^2*B={3 * M * M * B} | PASS={2 * total_sum > 3 * M * M * B}")
    print(f"  [PY CHECK 2 (RC < 2)    ] max_rc={max_rc} vs 2*M*B={2 * M * B} | PASS={max_rc < 2 * M * B}")
    print(f"  [PY CHECK 2b (ALL DIRS) ] maxCell={max_cell}, maxDiag={max_diag}, maxHalfH={max_half_h}, maxHalfV={max_half_v} | PASS={dir_ok}")
    print(f"  [PY CHECK 3 (PHASE-1)   ] K1={K1_PHASE1} slices on [0, {r0}/{M}] | PASS={p1_ok}")

    all_ok = mass_rc_ok and dir_ok and p1_ok

    # Tightest leaf check (0-based stage 370 = after 371 batches, plus after 370 batches)
    assert snap_after_370 is not None and snap_after_371 is not None
    val_370 = exact_subcell_sup_alpha_int(
        snap_after_370, transpose_flat(snap_after_370, M), M, B, TIGHTEST_Q, TIGHTEST_NS, TIGHTEST_A, TIGHTEST_B
    )
    val_371 = exact_subcell_sup_alpha_int(
        snap_after_371, transpose_flat(snap_after_371, M), M, B, TIGHTEST_Q, TIGHTEST_NS, TIGHTEST_A, TIGHTEST_B
    )
    t370_ok = (val_370 == TIGHTEST_EXPECTED_AFTER_370) and check_alpha_strict_lt1(val_370, TIGHTEST_NS)
    t371_ok = (val_371 == TIGHTEST_EXPECTED_AFTER_371) and check_alpha_strict_lt1(val_371, TIGHTEST_NS)
    print(
        f"  [PY TIGHTEST LEAF st=370 (371st batch)] A_sub={val_371} == {TIGHTEST_EXPECTED_AFTER_371} "
        f"| <1={check_alpha_strict_lt1(val_371, TIGHTEST_NS)} | PASS={t371_ok}"
    )
    print(
        f"  [PY BATCH-370 CHECK (0-based st=369)  ] A_sub={val_370} == {TIGHTEST_EXPECTED_AFTER_370} "
        f"| <1={check_alpha_strict_lt1(val_370, TIGHTEST_NS)} | PASS={t370_ok}"
    )
    all_ok = all_ok and t370_ok and t371_ok

    # 6-depth final-grid bit-exact audit (Table 3)
    for q, nS, a, b, expected in FINAL_AUDIT_PTS:
        got = exact_subcell_sup_alpha_int(r_final, r_final_t, M, B, q, nS, a, b)
        eq = got == expected
        all_ok = all_ok and eq
        print(f"  [PY 6-DEPTH AUDIT (q={q}, N_s={nS}, ({a},{b}))] got={got} == expected={expected} | MATCH={eq}")

    print(f"  Audit elapsed: {time.monotonic() - t0:.2f}s | AUDIT_PASS={all_ok}")

    if not args.full and args.stages is None:
        return 0 if all_ok else 1

    # Stage traversal mode (--full or --stages S0 S1)
    s0, s1 = (0, K) if args.full else (max(0, args.stages[0]), min(K, args.stages[1]))
    exit_groups: List[List[int]] = [[] for _ in range(K)]
    for flat, sl in enumerate(s_last):
        if sl >= 0:
            exit_groups[sl].append(flat)

    r_run = [0] * (M * M)
    for r in range(r0):
        base = r * M
        for c in range(M):
            r_run[base + c] = d1

    total_leaves = [0] * len(LEVELS)
    failed_cells = 0
    checked_cells = 0
    g_w_num, g_w_den = 0, 1
    g_w_info = (0, 1, 1, 0, 0, 0)

    for s in range(s1):
        for flat, iv in stages[s]:
            if iv > 0:
                r_run[flat] += iv
        if s < s0:
            continue
        eg = exit_groups[s]
        if not eg:
            continue
        r_run_t = transpose_flat(r_run, M)
        if args.workers > 1 and len(eg) > 1:
            n_w = min(args.workers, len(eg))
            chunk = (len(eg) + n_w - 1) // n_w
            jobs = [(r_run, r_run_t, M, B, eg[i : i + chunk]) for i in range(0, len(eg), chunk)]
            with ProcessPoolExecutor(max_workers=n_w) as ex:
                results = list(ex.map(_verify_cell_chunk, jobs))
        else:
            results = [_verify_cell_chunk((r_run, r_run_t, M, B, eg))]

        for f_cnt, l_cnt, wa, wns, wq, ca, cb, n_done in results:
            failed_cells += f_cnt
            checked_cells += n_done
            for i in range(len(LEVELS)):
                total_leaves[i] += l_cnt[i]
            lhs = 6 * PI2_LO_DEN * wa
            rhs = PI2_LO_NUM * wns * Q_SCALE * Q_SCALE
            if lhs * g_w_den > g_w_num * rhs:
                g_w_num, g_w_den = lhs, rhs
                g_w_info = (s, wq, wns, ca, cb, wa)

        if (s + 1) % 20 == 0 or s + 1 == s1:
            print(
                f"    [PY] stage {s + 1}/{s1} (cells={checked_cells}): "
                f"failed={failed_cells}, leaves={total_leaves} ({time.monotonic() - t0:.1f}s)",
                flush=True,
            )

    print(
        f"  [PY STAGE RANGE [{s0}, {s1}) COMPLETE] checked={checked_cells}, failed={failed_cells}, "
        f"total_leaves={sum(total_leaves)} {total_leaves}, worst={g_w_info}"
    )
    all_ok = all_ok and (failed_cells == 0)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
