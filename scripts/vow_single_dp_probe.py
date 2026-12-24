#!/usr/bin/env python3
"""
vow_single_dp_probe.py — Exact & Monte-Carlo probe of low-memory single-collision
distinguished-point (DP) parallel collision search on true uniform random mappings
f: [N] -> [N].

Measures:
1. Exact finite-N non-DP cycle trapping probability vs exact deferred-decisions
   closed-form formula p_trap(N, d) and continuum limit 1 - c*sqrt(pi/2)*exp(c^2/2)*erfc(c/sqrt(2)).
2. Single-processor & m-processor parallel DP collision search (low memory w << sqrt(N)):
   expected total steps and wall-clock steps to first DETECTED collision vs
   (1/m)*sqrt(pi*N/2) + 1/theta across c = theta*sqrt(N) in [0.5, 64] and m in {1, 4, 16, 64}.
3. Decomposition of finite-N & low-theta defects:
   - non-DP cycle trapping / self-collision waste,
   - cutoff L_max = c3 / theta misses,
   - post-collision DP detection delay ("trail paradox" & coalescence shrinkage),
   - finite-table overwrite loss in single-collision search.
"""

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import erfc


def exact_p_trap_finite_N(N: int, d: int) -> float:
    """Exact finite-N deferred-decisions probability that a single walk from
    uniform x_0 in [N] enters a non-DP cycle before hitting D (|D| = d).

    Note: In standard vOW (vow.c), step 1 is x_1 = f(x_0), then check x_1 in D.
    A walk starting at x_0 is trapped in a non-DP cycle iff the sequence
    x_0, x_1=f(x_0), x_2=f(x_1), ... repeats a vertex BEFORE hitting D at step >= 1.
    At step k >= 1 (given x_0..x_{k-1} distinct and x_1..x_{k-1} not in D):
      - Wait: x_0 may or may not be in D!
        Case A (x_0 not in D, prob (N-d)/N): x_k hits D (prob d/N), hits {x_0..x_{k-1}} (prob k/N),
        or fresh non-DP (prob (N - d - k)/N).
        Case B (x_0 in D, prob d/N): x_k hits D (prob d/N, which INCLUDES x_0!),
        hits {x_1..x_{k-1}} (prob (k-1)/N), or fresh non-DP (prob (N - d - (k-1))/N).
    We compute BOTH the exact step-1-check formula (matching vow.c) and the step-0-check formula!
    """
    # Step-0 check (walk stops immediately if x_0 in D; non-DP starts only):
    # Actually let's compute exact step-1 check (matching vow.c):
    # Case A: x_0 not in D (prob (N-d)/N)
    p_A = 0.0
    surv = 1.0
    for k in range(1, N - d + 1):
        p_A += surv * (k / N)
        surv *= (N - d - k) / N
        if surv < 1e-18:
            break
    # Case B: x_0 in D (prob d/N). At step k=1, x_1 in D includes x_0, so cycle prob at k=1 is 0.
    # For k >= 2, hits {x_1..x_{k-1}} with prob (k-1)/N, hits D with prob d/N.
    p_B = 0.0
    surv = 1.0
    for k in range(1, N - d + 2):
        p_B += surv * ((k - 1) / N)
        surv *= (N - d - k + 1) / N
        if surv < 1e-18:
            break
    p_step1 = ((N - d) / N) * p_A + (d / N) * p_B
    return p_step1, ((N - d) / N) * p_A


def continuum_p_trap(c: float) -> float:
    """Exact continuum limit as N -> inf, d = c*sqrt(N):
    int_0^inf u * exp(-c*u - u^2/2) du = 1 - c*sqrt(pi/2)*exp(c^2/2)*erfc(c/sqrt(2)).
    Uses erfcx for numerical stability at large c.
    """
    from scipy.special import erfcx
    return 1.0 - c * math.sqrt(math.pi / 2.0) * erfcx(c / math.sqrt(2.0))


def _sim_trapping_worker(args):
    N, d, n_maps, walks_per_map, seed = args
    rng = np.random.default_rng(seed)
    trapped = 0
    total = 0
    step_sum_dp = 0
    step_sum_trap = 0
    for _ in range(n_maps):
        # Lazy dict per map for walks_per_map independent walks (actually fresh map per walk is cleaner,
        # OR multiple walks per full random map!). For N <= 2^18 we can allocate array!
        if N <= 2**18:
            f = rng.integers(0, N, size=N, dtype=np.int32)
            starts = rng.integers(0, N, size=walks_per_map, dtype=np.int32)
            for s0 in starts:
                x = int(s0)
                seen = {x}
                steps = 0
                while True:
                    x = int(f[x])
                    steps += 1
                    if x < d:
                        step_sum_dp += steps
                        break
                    if x in seen:
                        trapped += 1
                        step_sum_trap += steps
                        break
                    seen.add(x)
                total += 1
        else:
            # Lazy single walk per fresh map
            for _w in range(walks_per_map):
                f = {}
                x = int(rng.integers(0, N))
                seen = {x}
                steps = 0
                while True:
                    nx = f.get(x)
                    if nx is None:
                        nx = int(rng.integers(0, N))
                        f[x] = nx
                    x = nx
                    steps += 1
                    if x < d:
                        step_sum_dp += steps
                        break
                    if x in seen:
                        trapped += 1
                        step_sum_trap += steps
                        break
                    seen.add(x)
                total += 1
    return trapped, total, step_sum_dp, step_sum_trap


def run_trapping_experiment():
    print("=" * 95)
    print("EXPERIMENT 1: NON-DP CYCLE TRAPPING PROBABILITY (EXACT DEFERRED DECISIONS vs RANDOM MAPS)")
    print("=" * 95)
    results = []
    N = 2**16
    sqrtN = math.sqrt(N)
    c_values = [0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0]
    for c in c_values:
        d = max(1, int(round(c * sqrtN)))
        c_eff = d / sqrtN
        p_exact, _ = exact_p_trap_finite_N(N, d)
        p_cont = continuum_p_trap(c_eff)
        # 8 workers x 25 maps x 40 walks = 8000 walks (wait: on 200 independent maps, 40 walks/map)
        tasks = [(N, d, 25, 40, 1000 + i * 31 + int(c * 100)) for i in range(8)]
        with ProcessPoolExecutor(max_workers=8) as ex:
            outs = list(ex.map(_sim_trapping_worker, tasks))
        trapped = sum(o[0] for o in outs)
        total = sum(o[1] for o in outs)
        p_emp = trapped / total
        se = math.sqrt(p_emp * (1 - p_emp) / total)
        ub_simple = 1.0 / (c_eff ** 2) if c_eff > 1 else 1.0
        print(f"c={c_eff:6.3f} (d={d:5d}) | emp={p_emp:.5f} +/- {se:.5f} | exact_N={p_exact:.5f} | cont={p_cont:.5f} | 1/c^2={ub_simple:.5f}")
        results.append({
            "N": N, "d": d, "c": c_eff, "p_emp": p_emp, "se": se,
            "p_exact_N": p_exact, "p_cont": p_cont, "ub_1_over_c2": ub_simple
        })
    return results


def _sim_single_dp_worker(args):
    """Simulate m-processor parallel single-collision DP search on true uniform random maps
    using lazy deferred decisions (works cleanly up to N = 2^20!)."""
    N, d, m, Lmax, table_w, n_trials, seed = args
    rng = np.random.default_rng(seed)
    wall_steps = []
    tot_steps = []
    first_coll_wall = []
    detect_delay_wall = []
    aborted_trails = []
    dps_stored = []
    self_coll_first = 0
    missed_by_overwrite = 0

    for _ in range(n_trials):
        f = {}
        # Active state of m processors:
        # Each processor i has (x0, x, steps, trail_id)
        x0 = [int(rng.integers(0, N)) for _ in range(m)]
        x = list(x0)
        steps = [0] * m
        # Track first actual collision across all visited vertices (for decomposition!)
        visited = {}  # state -> (proc_idx, trail_id, step_in_trail)
        trail_counter = list(range(m))
        next_tid = m
        for i in range(m):
            visited[x[i]] = (i, trail_counter[i], 0)

        first_coll_t = None
        first_coll_was_self = False

        # DP table: if table_w is None => unlimited dict; else direct-mapped overwrite table of size table_w
        if table_w is None:
            dp_table = {}  # dp -> (x0, length)
        else:
            tab_dp = [-1] * table_w
            tab_x0 = [-1] * table_w
            tab_len = [-1] * table_w

        t_wall = 0
        aborts = 0
        n_dps = 0
        found = False
        ov_miss = 0

        while not found:
            t_wall += 1
            for i in range(m):
                cur = x[i]
                nx = f.get(cur)
                if nx is None:
                    nx = int(rng.integers(0, N))
                    f[cur] = nx
                x[i] = nx
                steps[i] += 1

                if first_coll_t is None:
                    prev = visited.get(nx)
                    if prev is not None:
                        first_coll_t = t_wall
                        if prev[1] == trail_counter[i]:
                            first_coll_was_self = True
                    else:
                        visited[nx] = (i, trail_counter[i], steps[i])

                if nx < d:
                    # Hit distinguished point!
                    n_dps += 1
                    if table_w is None:
                        old = dp_table.get(nx)
                        if old is not None:
                            # Verify it is a real collision (not Robin Hood!)
                            ox0, olen = old
                            a0, la = ox0, olen
                            b0, lb = x0[i], steps[i]
                            if la < lb:
                                a0, b0 = b0, a0
                                la, lb = lb, la
                            pa, pb = a0, b0
                            for _s in range(la - lb):
                                pa = f[pa]
                            if pa != pb:
                                found = True
                                break
                        dp_table[nx] = (x0[i], steps[i])
                    else:
                        slot = nx % table_w
                        if tab_dp[slot] == nx:
                            a0, la = tab_x0[slot], tab_len[slot]
                            b0, lb = x0[i], steps[i]
                            if la < lb:
                                a0, b0 = b0, a0
                                la, lb = lb, la
                            pa, pb = a0, b0
                            for _s in range(la - lb):
                                pa = f[pa]
                            if pa != pb:
                                found = True
                                break
                        elif tab_dp[slot] != -1:
                            ov_miss += 1
                        tab_dp[slot] = nx
                        tab_x0[slot] = x0[i]
                        tab_len[slot] = steps[i]

                    # Restart processor i
                    nx0 = int(rng.integers(0, N))
                    x0[i] = nx0
                    x[i] = nx0
                    steps[i] = 0
                    trail_counter[i] = next_tid
                    next_tid += 1
                    if first_coll_t is None and nx0 not in visited:
                        visited[nx0] = (i, trail_counter[i], 0)
                elif steps[i] >= Lmax:
                    aborts += 1
                    nx0 = int(rng.integers(0, N))
                    x0[i] = nx0
                    x[i] = nx0
                    steps[i] = 0
                    trail_counter[i] = next_tid
                    next_tid += 1
                    if first_coll_t is None and nx0 not in visited:
                        visited[nx0] = (i, trail_counter[i], 0)

        wall_steps.append(t_wall)
        tot_steps.append(t_wall * m)
        first_coll_wall.append(first_coll_t if first_coll_t is not None else t_wall)
        detect_delay_wall.append(t_wall - (first_coll_t if first_coll_t is not None else t_wall))
        aborted_trails.append(aborts)
        dps_stored.append(n_dps)
        if first_coll_was_self:
            self_coll_first += 1
        if ov_miss > 0:
            missed_by_overwrite += 1

    return (wall_steps, tot_steps, first_coll_wall, detect_delay_wall,
            aborted_trails, dps_stored, self_coll_first, missed_by_overwrite)


def run_single_collision_experiment():
    print("\n" + "=" * 115)
    print("EXPERIMENT 2: PARALLEL LOW-MEMORY SINGLE-COLLISION DP SEARCH (EXACT WORK vs vOW FORMULA)")
    print("=" * 115)
    results = []
    # Sweep c = theta*sqrt(N) and processor count m at N = 2^16, plus scaling check at N = 2^18 and 2^20!
    configs = [
        # (N, c, m, c3, table_w, n_trials_total)
        (2**16, 1.0,  1, 20.0, None, 400),
        (2**16, 2.0,  1, 20.0, None, 400),
        (2**16, 4.0,  1, 20.0, None, 400),
        (2**16, 8.0,  1, 20.0, None, 400),
        (2**16, 16.0, 1, 20.0, None, 400),
        (2**16, 32.0, 1, 20.0, None, 400),
        # Cutoff c3 sensitivity at c=8, m=1:
        (2**16, 8.0,  1, 3.0,  None, 400),
        (2**16, 8.0,  1, 5.0,  None, 400),
        (2**16, 8.0,  1, 10.0, None, 400),
        # Parallel scaling m in {1, 4, 16, 64} at N=2^18, c=16 (theta = 16/512 = 1/32, avg trail = 32):
        (2**18, 16.0, 1,  20.0, None, 320),
        (2**18, 16.0, 4,  20.0, None, 320),
        (2**18, 16.0, 16, 20.0, None, 320),
        (2**18, 16.0, 64, 20.0, None, 320),
        # Low-memory finite-w overwrite test at N=2^18, c=16 (expected DPs ~ 1.25*16 = 20):
        (2**18, 16.0, 4,  20.0, 8,   320),
        (2**18, 16.0, 4,  20.0, 16,  320),
        (2**18, 16.0, 4,  20.0, 64,  320),
        # Large N = 2^20 verification:
        (2**20, 4.0,  4,  20.0, None, 160),
        (2**20, 16.0, 4,  20.0, None, 160),
        (2**20, 32.0, 16, 20.0, None, 160),
    ]
    for idx, (N, c, m, c3, tw, ntot) in enumerate(configs):
        sqrtN = math.sqrt(N)
        d = max(1, int(round(c * sqrtN)))
        theta = d / N
        c_eff = d / sqrtN
        Lmax = int(math.ceil(c3 / theta))
        per_w = ntot // 8
        tasks = [(N, d, m, Lmax, tw, per_w, 5000 + idx * 97 + w_i) for w_i in range(8)]
        with ProcessPoolExecutor(max_workers=8) as ex:
            outs = list(ex.map(_sim_single_dp_worker, tasks))
        wall = np.concatenate([o[0] for o in outs])
        tot = np.concatenate([o[1] for o in outs])
        fcol = np.concatenate([o[2] for o in outs])
        delay = np.concatenate([o[3] for o in outs])
        aborts = np.concatenate([o[4] for o in outs])
        dps = np.concatenate([o[5] for o in outs])
        self_frac = sum(o[6] for o in outs) / len(wall)

        vow_pred = math.sqrt(math.pi * N / 2.0) / m + 1.0 / theta
        bday_pred = math.sqrt(math.pi * N / 2.0) / m
        mean_wall = float(np.mean(wall))
        se_wall = float(np.std(wall) / math.sqrt(len(wall)))
        ratio = mean_wall / vow_pred
        tw_str = "inf" if tw is None else str(tw)
        print(f"N=2^{int(math.log2(N)):2d} c={c_eff:5.1f} m={m:2d} c3={c3:4.1f} w={tw_str:>3s} | "
              f"wall={mean_wall:7.1f}+/-{se_wall:5.1f} vs vOW={vow_pred:7.1f} (ratio={ratio:.4f}) | "
              f"1st_col={np.mean(fcol):6.1f} (bday={bday_pred:6.1f}) | delay*th={np.mean(delay)*theta:.3f} | "
              f"self1st={self_frac:.3f} | aborts={np.mean(aborts):.2f} | dps={np.mean(dps):.1f}")
        results.append({
            "N": N, "c": c_eff, "m": m, "c3": c3, "table_w": tw, "n_trials": len(wall),
            "mean_wall": mean_wall, "se_wall": se_wall, "vow_pred": vow_pred, "ratio": ratio,
            "mean_first_col_wall": float(np.mean(fcol)), "bday_pred": bday_pred,
            "mean_delay_times_theta": float(np.mean(delay) * theta),
            "self_coll_first_frac": self_frac, "mean_aborts": float(np.mean(aborts)),
            "mean_dps": float(np.mean(dps)),
        })
    return results


if __name__ == "__main__":
    t0 = time.time()
    r1 = run_trapping_experiment()
    r2 = run_single_collision_experiment()
    out_path = os.path.join(os.path.dirname(__file__), "vow_single_dp_results.json")
    with open(out_path, "w") as fp:
        json.dump({"trapping": r1, "single_collision": r2, "elapsed_sec": time.time() - t0}, fp, indent=2)
    print(f"\nSaved results to {out_path} in {time.time() - t0:.1f}s")
