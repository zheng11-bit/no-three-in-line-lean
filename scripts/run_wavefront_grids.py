"""
Deterministic, reproducible algebra-free wavefront + greedy completion generator
for composite integer grids [0, n)^2 (n in {2000, 4000, 6000}), realizing Section 9.1
and Table 2 (`tab:composite-grids`).

Reads `data/cert_M400_g2.5.txt`, coarse-bins the 400 x 400 schedule 5 x 5 -> 80 x 80,
executes Phase-1 thin-strip sweep (br = 0..29) followed by the 594 Phase-2 wavefront stages
with exact geometric collinearity deletion (skipping draws whose chosen 80 x 80 cell is already
full/blocked), then performs uniform random greedy completion on remaining open sites.
Saves exact integer point coordinates to `data/grid_gp_n{n}.txt` and metadata to
`data/grid_gp_summary.json`.
"""
import json
import pathlib
import time
import numpy as np
from numba import njit


@njit(cache=True)
def _gcd(a: int, b: int) -> int:
    while b != 0:
        a, b = b, a % b
    return a


@njit(cache=True)
def _place_and_block(blocked: np.ndarray, sx_arr: np.ndarray, sy_arr: np.ndarray, count: int, wx: int, wy: int, n: int):
    """Add (wx, wy) to placed arrays at index `count` and mark all collinear lattice points in [0, n)^2."""
    blocked[wx, wy] = 1
    for i in range(count):
        px = sx_arr[i]
        py = sy_arr[i]
        dx = wx - px
        dy = wy - py
        adx = dx if dx >= 0 else -dx
        ady = dy if dy >= 0 else -dy
        g = _gcd(adx, ady)
        step_x = dx // g
        step_y = dy // g
        x = wx + step_x
        y = wy + step_y
        while 0 <= x < n and 0 <= y < n:
            blocked[x, y] = 1
            x += step_x
            y += step_y
        x = wx - step_x
        y = wy - step_y
        while 0 <= x < n and 0 <= y < n:
            blocked[x, y] = 1
            x -= step_x
            y -= step_y
    sx_arr[count] = wx
    sy_arr[count] = wy
    return count + 1


@njit(cache=True)
def _next_rand(state: np.uint64):
    state ^= state >> np.uint64(12)
    state ^= state << np.uint64(25)
    state ^= state >> np.uint64(27)
    return state * np.uint64(0x2545F4914F6CDD1D), state


@njit(cache=True)
def run_wavefront_numba(
    n: int,
    stage_FlatBins: np.ndarray,
    stage_Offsets: np.ndarray,
    seed: int,
):
    """
    Execute scheduled draws given as a flat array of 80x80 bin indices `stage_FlatBins`
    grouped by stages `stage_Offsets`, followed by uniform greedy completion.
    Uses a deterministic XorShift64* PRNG for platform-independent reproducibility.
    """
    state = np.uint64(seed) ^ np.uint64(0x9E3779B97F4A7C15)

    blocked = np.zeros((n, n), dtype=np.uint8)
    max_pts = 2 * n + 10
    sx_arr = np.empty(max_pts, dtype=np.int64)
    sy_arr = np.empty(max_pts, dtype=np.int64)
    count = 0

    cell_w = n // 80
    buf_x = np.empty(cell_w * cell_w + 4, dtype=np.int64)
    buf_y = np.empty(cell_w * cell_w + 4, dtype=np.int64)

    total_draws = stage_FlatBins.shape[0]
    for draw_idx in range(total_draws):
        bflat = stage_FlatBins[draw_idx]
        br = bflat // 80
        bc = bflat % 80
        x0 = bc * cell_w
        x1 = x0 + cell_w
        y0 = br * cell_w
        y1 = y0 + cell_w
        m_open = 0
        for x in range(x0, x1):
            for y in range(y0, y1):
                if blocked[x, y] == 0:
                    buf_x[m_open] = x
                    buf_y[m_open] = y
                    m_open += 1
        if m_open > 0:
            rv, state = _next_rand(state)
            pick = int(rv % np.uint64(m_open))
            wx = int(buf_x[pick])
            wy = int(buf_y[pick])
            count = _place_and_block(blocked, sx_arr, sy_arr, count, wx, wy, n)

    sched_count = count

    # Collect all remaining open sites across [0, n)^2
    open_cap = 0
    for x in range(n):
        for y in range(n):
            if blocked[x, y] == 0:
                open_cap += 1

    open_left = open_cap
    rem_x = np.empty(open_cap, dtype=np.int64)
    rem_y = np.empty(open_cap, dtype=np.int64)
    idx = 0
    for x in range(n):
        for y in range(n):
            if blocked[x, y] == 0:
                rem_x[idx] = x
                rem_y[idx] = y
                idx += 1

    # Fisher-Yates shuffle remaining open sites using deterministic PRNG and greedily complete!
    for i in range(open_cap - 1, 0, -1):
        rv, state = _next_rand(state)
        j = int(rv % np.uint64(i + 1))
        tx = rem_x[i]; rem_x[i] = rem_x[j]; rem_x[j] = tx
        ty = rem_y[i]; rem_y[i] = rem_y[j]; rem_y[j] = ty

    for i in range(open_cap):
        wx = int(rem_x[i])
        wy = int(rem_y[i])
        if blocked[wx, wy] == 0:
            count = _place_and_block(blocked, sx_arr, sy_arr, count, wx, wy, n)

    return sx_arr[:count].copy(), sy_arr[:count].copy(), sched_count, open_left, count


def build_scheduled_draws(cert_path: pathlib.Path, n: int, rng: np.random.Generator):
    lines = [ln.strip() for ln in cert_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    M, B, r0, d1, K = map(int, lines[0].split())
    assert (M, B, r0, d1, K) == (400, 10000, 150, 19960, 594)
    scale = 1999.0 / 2000.0
    denom = float(M * M * B)

    draws_list = []
    offsets = [0]
    cum_mass = 0.0
    prev_steps = 0

    # Phase 1: 30 coarse horizontal strips br = 0..29 (rows 5*br .. 5*br+4, all 400 cols)
    for br in range(r0 // 5):
        strip_sum = 5 * M * d1
        cum_mass += scale * (strip_sum / denom)
        target_steps = int(round(cum_mass * n))
        k_steps = target_steps - prev_steps
        prev_steps = target_steps
        if k_steps > 0:
            # Uniform across the 80 x-bins in strip br, stratified + shuffled
            q, rem = divmod(k_steps, 80)
            bcs = np.tile(np.arange(80, dtype=np.int64), q)
            if rem > 0:
                extra = rng.choice(80, size=rem, replace=False)
                bcs = np.concatenate([bcs, extra])
            rng.shuffle(bcs)
            draws_list.append(br * 80 + bcs)
            offsets.append(prev_steps)

    # Phase 2: 594 wavefront batches coarse-binned 5x5 -> 80x80
    idx = 1
    for _s in range(K):
        cnt = int(lines[idx]); idx += 1
        bin_weights = np.zeros(80 * 80, dtype=np.float64)
        if cnt > 0:
            nums = list(map(int, lines[idx].split())); idx += 1
            for i in range(cnt):
                flat = nums[2 * i]
                iv = nums[2 * i + 1]
                if iv > 0:
                    r, c = divmod(flat, M)
                    bflat = (r // 5) * 80 + (c // 5)
                    bin_weights[bflat] += iv
        stage_sum = float(bin_weights.sum())
        if stage_sum > 0:
            cum_mass += scale * (stage_sum / denom)
            target_steps = int(round(cum_mass * n))
            k_steps = target_steps - prev_steps
            prev_steps = target_steps
            if k_steps > 0:
                probs = bin_weights / stage_sum
                chosen = rng.choice(80 * 80, size=k_steps, replace=True, p=probs).astype(np.int64)
                draws_list.append(chosen)
                offsets.append(prev_steps)

    return np.concatenate(draws_list), np.array(offsets, dtype=np.int64)


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    cert_path = root / "data" / "cert_M400_g2.5.txt"
    data_dir = root / "data"
    BaseSeed = 20261130

    summary = {}
    for n in (2000, 4000, 6000):
        t0 = time.time()
        seed_n = BaseSeed + n
        rng = np.random.default_rng(seed_n)
        flat_bins, offsets = build_scheduled_draws(cert_path, n, rng)
        xs, ys, sched_cnt, open_left, final_cnt = run_wavefront_numba(n, flat_bins, offsets, seed_n)
        dt = time.time() - t0
        ratio = final_cnt / float(n)
        sched_ratio = sched_cnt / float(n)
        print(
            f"n={n} (seed={seed_n}): scheduled={sched_cnt} ({sched_ratio:.4f}n), "
            f"open_left={open_left}, final={final_cnt} ({ratio:.4f}n) [{dt:.2f}s]"
        )

        # Sort coordinates lexicographically for deterministic canonical file output
        order = np.lexsort((ys, xs))
        xs_s = xs[order]
        ys_s = ys[order]
        out_file = data_dir / f"grid_gp_n{n}.txt"
        header = (
            f"# No-three-in-line general-position point set on [0, {n})^2 (E = 0 collinear triples)\n"
            f"# Generated by scripts/run_wavefront_grids.py from data/cert_M400_g2.5.txt (80x80 coarse wavefront + greedy completion)\n"
            f"# n={n} seed={seed_n} scheduled={sched_cnt} open_left={open_left} final={final_cnt} ratio={ratio:.6f}\n"
        )
        body = "\n".join(f"{int(x)} {int(y)}" for x, y in zip(xs_s, ys_s)) + "\n"
        out_file.write_text(header + body, encoding="utf-8")

        summary[str(n)] = {
            "n": n,
            "seed": seed_n,
            "scheduled": int(sched_cnt),
            "scheduled_ratio": round(sched_ratio, 6),
            "open_left": int(open_left),
            "final": int(final_cnt),
            "ratio": round(ratio, 6),
            "triples": 0,
            "file": f"data/grid_gp_n{n}.txt",
        }

    summary_path = data_dir / "grid_gp_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Saved summary to {summary_path}")


if __name__ == "__main__":
    main()
