"""
Independent exact-integer collinearity & bounds verifier for finite-grid general-position
point sets saved in `data/grid_gp_n*.txt`.

Uses strictly exact 64-bit integer GCD reduction (zero floating-point arithmetic):
after sorting points lexicographically p_0 < p_1 < ... < p_{m-1}, every unordered collinear
triple {p_i, p_j, p_k} (i < j < k) is counted uniquely at its lexicographically smallest
point p_i via the primitive direction prim(p_j - p_i) == prim(p_k - p_i).
"""
import json
import math
import pathlib
import sys
import numpy as np
from numba import njit


@njit(cache=True)
def _gcd_int64(a: int, b: int) -> int:
    while b != 0:
        a, b = b, a % b
    return a


@njit(cache=True)
def count_collinear_triples_exact(xs: np.ndarray, ys: np.ndarray, n: int) -> int:
    """Return exact count of unordered collinear triples among sorted distinct points (xs, ys)."""
    m = xs.shape[0]
    stride = 2 * n + 3
    total_triples = 0
    for i in range(m - 2):
        xi = xs[i]
        yi = ys[i]
        rem = m - 1 - i
        keys = np.empty(rem, dtype=np.int64)
        for idx in range(rem):
            j = i + 1 + idx
            dx = xs[j] - xi
            dy = ys[j] - yi
            adx = dx if dx >= 0 else -dx
            ady = dy if dy >= 0 else -dy
            g = _gcd_int64(adx, ady)
            sx = dx // g
            sy = dy // g
            keys[idx] = (sx + n) * stride + (sy + n)
        keys.sort()
        run = 1
        for idx in range(1, rem):
            if keys[idx] == keys[idx - 1]:
                run += 1
            else:
                if run >= 2:
                    total_triples += (run * (run - 1)) // 2
                run = 1
        if run >= 2:
            total_triples += (run * (run - 1)) // 2
    return total_triples


def verify_point_file(path: pathlib.Path, expected_n: int):
    pts = []
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        assert len(parts) == 2, f"Invalid coordinate line in {path}: {s!r}"
        x, y = int(parts[0]), int(parts[1])
        assert 0 <= x < expected_n and 0 <= y < expected_n, (
            f"Out-of-bounds point ({x}, {y}) for n={expected_n} in {path}"
        )
        pts.append((x, y))

    assert len(set(pts)) == len(pts), f"Duplicate points found in {path}!"
    pts.sort()
    xs = np.array([p[0] for p in pts], dtype=np.int64)
    ys = np.array([p[1] for p in pts], dtype=np.int64)
    triples = int(count_collinear_triples_exact(xs, ys, expected_n))
    return len(pts), triples


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    data_dir = root / "data"
    summary_path = data_dir / "grid_gp_summary.json"

    # Self-test on known collinear configuration {(0,0),(1,0),(2,0),(2,1),(2,2),(3,2)} -> E = 3!
    tx = np.array([0, 1, 2, 2, 2, 3], dtype=np.int64)
    ty = np.array([0, 0, 0, 1, 2, 2], dtype=np.int64)
    assert int(count_collinear_triples_exact(tx, ty, 10)) == 3, "Verifier self-test failed!"

    summary = json.loads(summary_path.read_text(encoding="utf-8")) if summary_path.exists() else {}
    all_ok = True
    for n in (2000, 4000, 6000):
        fpath = data_dir / f"grid_gp_n{n}.txt"
        if not fpath.exists():
            print(f"[MISSING] {fpath}")
            all_ok = False
            continue
        card, triples = verify_point_file(fpath, n)
        ratio = card / float(n)
        print(f"[VERIFY] n={n}: |S|={card} (|S|/n = {ratio:.4f}), collinear triples E={triples}")
        if triples != 0:
            all_ok = False
        if str(n) in summary:
            rec = summary[str(n)]
            assert rec["final"] == card, f"Summary mismatch for n={n}: {rec['final']} != {card}"
            assert rec["triples"] == triples == 0

    if not all_ok:
        sys.exit(1)
    print("ALL FINITE-GRID GENERAL-POSITION WITNESSES VERIFIED (E = 0 EXACTLY).")


if __name__ == "__main__":
    main()
