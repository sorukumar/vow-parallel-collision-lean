#!/usr/bin/env python3
"""
vow_golden_probe.py — Exact & Monte-Carlo probe of van Oorschot-Wiener (1999)
Golden-Collision Search on true uniform random mappings f_v: [N] -> [N].

Tests and compares FOUR exact memory-w disciplines on true lazy random mappings:
  1. OW   (Direct-Mapped Always-Overwrite, vOW 1999 / Costello et al. PKC 2020)
  2. KF   (Direct-Mapped Keep-First / No-Overwrite)
  3. SFP  (Static Fill-w-then-Probe: store w Phase-1 trails with zero overwrites,
           then read-only probe (beta-1)*w trails)
  4. FIFO (Sliding Window of the most recent w trails, zero slot overwrites)

Runs:
  Exp A: Single-version high-precision census (tot_col/w, dist_col/w, locate/sqrt(Nw),
         collect/sqrt(Nw), robin/w, abort/w, implied alpha_collect & alpha_total)
         across (c1, c2, c3) and scaling (N, w) up to N = 2^24, w = 512.
  Exp B: Full END-TO-END multi-version planted-golden-collision runs (switching versions
         until the unique planted golden collision (u*, v*) is actually recovered!),
         verifying E[total steps]*sqrt(w)/N^{3/2} directly against our analytical laws!
"""

import json
import math
import os
import time
from collections import deque
from concurrent.futures import ProcessPoolExecutor
import numpy as np


def _backtrack_pair(f, a0, la, b0, lb):
    """Exact vOW BacktrackGen_core: returns (is_collision, pair_or_None, locate_steps)."""
    if la < lb:
        a0, b0 = b0, a0
        la, lb = lb, la
    diff = la - lb
    pa, pb = a0, b0
    for _ in range(diff):
        pa = f[pa]
    loc = diff
    if pa == pb:
        return False, None, loc  # Robin Hood
    for _ in range(lb):
        npa = f[pa]
        npb = f[pb]
        loc += 2
        if npa == npb:
            pair = (pa, pb) if pa < pb else (pb, pa)
            return True, pair, loc
        pa, pb = npa, npb
    return False, None, loc


def _sim_single_version_worker(args):
    mode, N, w, c1, c2, c3, n_trials, seed = args
    rng = np.random.default_rng(seed)
    theta = c1 * math.sqrt(w / N)
    n_dp = max(1, int(round(theta * N)))
    K = max(1, int(round(c2 * w)))
    Lmax = int(math.ceil(c3 / theta))

    tot_cols_list = []
    dist_cols_list = []
    robins_list = []
    aborts_list = []
    c_steps_list = []
    l_steps_list = []

    for _ in range(n_trials):
        f = {}
        n_dp_found = 0
        tot_cols = 0
        robins = 0
        aborts = 0
        c_steps = 0
        l_steps = 0
        dist_set = set()

        if mode in ("OW", "KF"):
            tab_dp = [-1] * w
            tab_x0 = [-1] * w
            tab_len = [-1] * w
        elif mode == "SFP":
            # Phase 1 stores first w trails indexed by dp -> list of (x0, length)
            dp_dict = {}
        elif mode == "FIFO":
            # Exact sliding window of last w trails: deque of (dp, x0, length) + dict dp -> list of (id, x0, len)
            window = deque()
            dp_dict = {}
            trail_uid = 0

        while n_dp_found < K:
            x0 = int(rng.integers(0, N))
            x = x0
            steps = 0
            hit = False
            while steps < Lmax:
                nx = f.get(x)
                if nx is None:
                    nx = int(rng.integers(0, N))
                    f[x] = nx
                x = nx
                steps += 1
                if x < n_dp:
                    hit = True
                    break
            c_steps += steps
            if not hit:
                aborts += 1
                continue
            n_dp_found += 1

            if mode == "OW":
                slot = x % w
                if tab_dp[slot] == x:
                    ok, pair, loc = _backtrack_pair(f, tab_x0[slot], tab_len[slot], x0, steps)
                    l_steps += loc
                    if ok:
                        tot_cols += 1
                        dist_set.add(pair)
                    else:
                        robins += 1
                tab_dp[slot] = x
                tab_x0[slot] = x0
                tab_len[slot] = steps

            elif mode == "KF":
                slot = x % w
                if tab_dp[slot] == -1:
                    tab_dp[slot] = x
                    tab_x0[slot] = x0
                    tab_len[slot] = steps
                elif tab_dp[slot] == x:
                    ok, pair, loc = _backtrack_pair(f, tab_x0[slot], tab_len[slot], x0, steps)
                    l_steps += loc
                    if ok:
                        tot_cols += 1
                        dist_set.add(pair)
                    else:
                        robins += 1
                # Never overwrite occupied slot in KF!

            elif mode == "SFP":
                # Check against all stored Phase-1 trails with same DP
                bucket = dp_dict.get(x)
                if bucket is not None:
                    for (ox0, olen) in bucket:
                        ok, pair, loc = _backtrack_pair(f, ox0, olen, x0, steps)
                        l_steps += loc
                        if ok:
                            tot_cols += 1
                            dist_set.add(pair)
                        else:
                            robins += 1
                # Store ONLY during Phase 1 (first w trails); Phase 2 is strictly read-only!
                if n_dp_found <= w:
                    if bucket is None:
                        dp_dict[x] = [(x0, steps)]
                    else:
                        bucket.append((x0, steps))

            elif mode == "FIFO":
                bucket = dp_dict.get(x)
                if bucket is not None:
                    for (_uid, ox0, olen) in bucket:
                        ok, pair, loc = _backtrack_pair(f, ox0, olen, x0, steps)
                        l_steps += loc
                        if ok:
                            tot_cols += 1
                            dist_set.add(pair)
                        else:
                            robins += 1
                # Evict oldest if window full
                if len(window) >= w:
                    old_uid, old_dp = window.popleft()
                    ob = dp_dict[old_dp]
                    # Remove old_uid (always first in ob since FIFO!)
                    if ob[0][0] == old_uid:
                        ob.pop(0)
                    else:
                        dp_dict[old_dp] = [e for e in ob if e[0] != old_uid]
                    if not dp_dict[old_dp]:
                        del dp_dict[old_dp]
                trail_uid += 1
                window.append((trail_uid, x))
                if x in dp_dict:
                    dp_dict[x].append((trail_uid, x0, steps))
                else:
                    dp_dict[x] = [(trail_uid, x0, steps)]

        tot_cols_list.append(tot_cols / w)
        dist_cols_list.append(len(dist_set) / w)
        robins_list.append(robins / w)
        aborts_list.append(aborts / w)
        c_steps_list.append(c_steps / math.sqrt(N * w))
        l_steps_list.append(l_steps / math.sqrt(N * w))

    return (tot_cols_list, dist_cols_list, robins_list, aborts_list, c_steps_list, l_steps_list)


def run_exp_a():
    print("=" * 120)
    print("EXPERIMENT A: SINGLE-VERSION GOLDEN-COLLISION CENSUS ACROSS 4 MEMORY DISCIPLINES (TRUE RANDOM MAPS)")
    print("=" * 120)
    # Use N = 2^20, w = 128 (theta = c1 * 2^-6.5 ~ 0.011*c1) and scaling check at N = 2^22, w = 256!
    configs = [
        # (mode, N, w, c1, c2, c3, n_trials)
        # 1. Scaling check of standard vOW (OW, c1=2.25, c2=10, c3=20):
        ("OW",   2**18,  64, 2.25, 10.0, 20.0, 96),
        ("OW",   2**20, 128, 2.25, 10.0, 20.0, 64),
        ("OW",   2**22, 256, 2.25, 10.0, 20.0, 40),
        # 2. OW parameter sweep at N=2^20, w=128:
        ("OW",   2**20, 128, 1.50,  8.0, 20.0, 64),
        ("OW",   2**20, 128, 1.65,  8.5, 20.0, 64),
        ("OW",   2**20, 128, 1.80, 10.0, 20.0, 64),
        ("OW",   2**20, 128, 2.00, 10.0, 20.0, 64),
        ("OW",   2**20, 128, 2.50, 10.0, 20.0, 64),
        # 3. OW cutoff c3 sensitivity at (2.25, 10):
        ("OW",   2**20, 128, 2.25, 10.0,  4.0, 64),
        ("OW",   2**20, 128, 2.25, 10.0,  6.0, 64),
        ("OW",   2**20, 128, 2.25, 10.0, 10.0, 64),
        # 4. Keep-First (KF) head-to-head:
        ("KF",   2**20, 128, 2.25, 10.0, 20.0, 64),
        ("KF",   2**20, 128, 2.25,  5.0, 20.0, 64),
        ("KF",   2**20, 128, 1.65,  5.0, 20.0, 64),
        # 5. Static Fill-w-then-Probe (SFP) — verifying exact closed-form sqrt(2/3) & (1.07, 2.20)!
        ("SFP",  2**20, 128, math.sqrt(2/3), 1.0, 20.0, 96),
        ("SFP",  2**20, 128, 1.07,  2.20, 20.0, 96),
        ("SFP",  2**22, 256, 1.07,  2.20, 20.0, 48),
        ("SFP",  2**20, 128, 2.25,  2.85, 20.0, 96),
        # 6. FIFO Sliding Window of size w — verifying alpha_collect ~ 1.49 and alpha_total ~ 2.325!
        ("FIFO", 2**20, 128, 1.15,  4.0, 20.0, 64),
        ("FIFO", 2**20, 128, 1.25,  5.0, 20.0, 64),
        ("FIFO", 2**22, 256, 1.25,  5.0, 20.0, 40),
        ("FIFO", 2**20, 128, 2.25,  6.0, 20.0, 64),
        ("FIFO", 2**20, 128, 2.50,  8.0, 20.0, 64),
    ]
    results = []
    for idx, (mode, N, w, c1, c2, c3, ntot) in enumerate(configs):
        per_w = ntot // 8
        tasks = [(mode, N, w, c1, c2, c3, per_w, 20000 + idx * 131 + i) for i in range(8)]
        with ProcessPoolExecutor(max_workers=8) as ex:
            outs = list(ex.map(_sim_single_version_worker, tasks))
        tots = np.concatenate([o[0] for o in outs])
        dists = np.concatenate([o[1] for o in outs])
        robs = np.concatenate([o[2] for o in outs])
        abts = np.concatenate([o[3] for o in outs])
        csteps = np.concatenate([o[4] for o in outs])
        lsteps = np.concatenate([o[5] for o in outs])

        mt, st = float(np.mean(tots)), float(np.std(tots) / math.sqrt(len(tots)))
        md, sd = float(np.mean(dists)), float(np.std(dists) / math.sqrt(len(dists)))
        mc = float(np.mean(csteps))
        ml = float(np.mean(lsteps))
        # Exact implied golden-collision work constant:
        # P(golden in 1 version) = 2 * E[dist_cols] / (N - 1) ~ 2 * md * w / N
        # Expected versions = N / (2 * md * w)
        # Expected steps / (N^{3/2}/sqrt(w)) = (mc + ml) / (2 * md)
        # Use delta-method SE for alpha_c and alpha_tot:
        ac = mc / (2.0 * md)
        at = (mc + ml) / (2.0 * md)
        se_ac = ac * (sd / md)
        se_at = at * (sd / md)
        print(f"{mode:4s} N=2^{int(math.log2(N)):2d} w={w:3d} c1={c1:4.2f} c2={c2:4.2f} c3={c3:4.1f} | "
              f"tot/w={mt:.4f}+/-{st:.4f} dist/w={md:.4f}+/-{sd:.4f} | "
              f"col={mc:.3f} loc={ml:.3f} rob={np.mean(robs):.3f} | "
              f"a_col={ac:.4f}+/-{se_ac:.4f} a_tot={at:.4f}+/-{se_at:.4f}")
        results.append({
            "mode": mode, "N": N, "w": w, "c1": c1, "c2": c2, "c3": c3, "n_trials": len(tots),
            "tot_col_w": mt, "se_tot_col_w": st, "dist_col_w": md, "se_dist_col_w": sd,
            "robin_w": float(np.mean(robs)), "abort_w": float(np.mean(abts)),
            "collect_sqrtNw": mc, "locate_sqrtNw": ml,
            "alpha_collect": ac, "se_alpha_collect": se_ac,
            "alpha_total": at, "se_alpha_total": se_at,
        })
    return results


def _sim_end_to_end_golden_worker(args):
    """Run FULL multi-version golden-collision search until the ACTUAL planted
    golden collision (u*=0, v*=1 -> y*=2) is found!"""
    mode, N, w, c1, c2, c3, n_runs, seed = args
    rng = np.random.default_rng(seed)
    theta = c1 * math.sqrt(w / N)
    n_dp = max(1, int(round(theta * N)))
    K = max(1, int(round(c2 * w)))
    Lmax = int(math.ceil(c3 / theta))

    versions_list = []
    c_steps_list = []
    l_steps_list = []

    for _ in range(n_runs):
        found_golden = False
        n_vers = 0
        tot_c = 0
        tot_l = 0

        while not found_golden:
            n_vers += 1
            # Randomize DP shift per version OR equivalently plant golden collision at random distinct (u*, v* -> y*)!
            u_star = int(rng.integers(0, N))
            v_star = int(rng.integers(0, N - 1))
            if v_star >= u_star:
                v_star += 1
            y_star = int(rng.integers(0, N))
            gold_pair = (u_star, v_star) if u_star < v_star else (v_star, u_star)

            # Lazy random map conditioned on f(u*)=f(v*)=y* (exact planted golden collision!)
            f = {u_star: y_star, v_star: y_star}

            if mode == "OW":
                tab_dp = [-1] * w
                tab_x0 = [-1] * w
                tab_len = [-1] * w
            elif mode == "KF":
                tab_dp = [-1] * w
                tab_x0 = [-1] * w
                tab_len = [-1] * w
            elif mode == "SFP":
                dp_dict = {}
            elif mode == "FIFO":
                window = deque()
                dp_dict = {}
                trail_uid = 0

            n_dp_found = 0
            while n_dp_found < K and not found_golden:
                x0 = int(rng.integers(0, N))
                x = x0
                steps = 0
                hit = False
                while steps < Lmax:
                    nx = f.get(x)
                    if nx is None:
                        nx = int(rng.integers(0, N))
                        f[x] = nx
                    x = nx
                    steps += 1
                    if x < n_dp:
                        hit = True
                        break
                tot_c += steps
                if not hit:
                    continue
                n_dp_found += 1

                if mode in ("OW", "KF"):
                    slot = x % w
                    if tab_dp[slot] == x:
                        ok, pair, loc = _backtrack_pair(f, tab_x0[slot], tab_len[slot], x0, steps)
                        tot_l += loc
                        if ok and pair == gold_pair:
                            found_golden = True
                            break
                    if mode == "OW" or tab_dp[slot] == -1:
                        tab_dp[slot] = x
                        tab_x0[slot] = x0
                        tab_len[slot] = steps

                elif mode == "SFP":
                    bucket = dp_dict.get(x)
                    if bucket is not None:
                        for (ox0, olen) in bucket:
                            ok, pair, loc = _backtrack_pair(f, ox0, olen, x0, steps)
                            tot_l += loc
                            if ok and pair == gold_pair:
                                found_golden = True
                                break
                    if found_golden:
                        break
                    if n_dp_found <= w:
                        if bucket is None:
                            dp_dict[x] = [(x0, steps)]
                        else:
                            bucket.append((x0, steps))

                elif mode == "FIFO":
                    bucket = dp_dict.get(x)
                    if bucket is not None:
                        for (_uid, ox0, olen) in bucket:
                            ok, pair, loc = _backtrack_pair(f, ox0, olen, x0, steps)
                            tot_l += loc
                            if ok and pair == gold_pair:
                                found_golden = True
                                break
                    if found_golden:
                        break
                    if len(window) >= w:
                        old_uid, old_dp = window.popleft()
                        ob = dp_dict[old_dp]
                        if ob[0][0] == old_uid:
                            ob.pop(0)
                        else:
                            dp_dict[old_dp] = [e for e in ob if e[0] != old_uid]
                        if not dp_dict[old_dp]:
                            del dp_dict[old_dp]
                    trail_uid += 1
                    window.append((trail_uid, x))
                    if x in dp_dict:
                        dp_dict[x].append((trail_uid, x0, steps))
                    else:
                        dp_dict[x] = [(trail_uid, x0, steps)]

        versions_list.append(n_vers)
        c_steps_list.append(tot_c)
        l_steps_list.append(tot_l)

    return versions_list, c_steps_list, l_steps_list


def run_exp_b():
    print("\n" + "=" * 120)
    print("EXPERIMENT B: FULL END-TO-END PLANTED GOLDEN-COLLISION RECOVERY (MULTI-VERSION RUNS)")
    print("=" * 120)
    # Choose N = 2^14 = 16384, w = 64 => expected versions ~ 0.45 * 256 ~ 115 versions per run!
    # Also N = 2^15 = 32768, w = 128 => expected versions ~ 115!
    # Wait: at N=2^14, w=64, theta = c1 / 16 (at c1=1.07, theta=0.067; at c1=2.25, theta=0.141).
    # Better: N = 2^15 = 32768, w = 64 => theta = c1 / 22.63 (~0.047 at 1.07, ~0.099 at 2.25), ~230 versions/run, super fast!
    configs = [
        ("OW",   2**15, 64, 2.25, 10.0, 20.0, 128),
        ("OW",   2**15, 64, 1.65,  8.5, 20.0, 128),
        ("KF",   2**15, 64, 2.25, 10.0, 20.0, 128),
        ("SFP",  2**15, 64, 1.07,  2.20, 20.0, 128),
        ("FIFO", 2**15, 64, 1.25,  5.0, 20.0, 128),
        ("FIFO", 2**15, 64, 2.50,  8.0, 20.0, 128),
        # Optimal finite-w cutoff c3* ~ ln(c1^2 * w) runs (appended to preserve seeds of rows 0..5):
        ("SFP",  2**15, 64, 1.07,  2.20,  4.5, 160),
        ("FIFO", 2**15, 64, 1.15,  4.0,   5.0, 160),
    ]
    results = []
    for idx, (mode, N, w, c1, c2, c3, nruns) in enumerate(configs):
        per_w = nruns // 8
        tasks = [(mode, N, w, c1, c2, c3, per_w, 90000 + idx * 173 + i) for i in range(8)]
        with ProcessPoolExecutor(max_workers=8) as ex:
            outs = list(ex.map(_sim_end_to_end_golden_worker, tasks))
        vers = np.concatenate([o[0] for o in outs])
        cs = np.concatenate([o[1] for o in outs])
        ls = np.concatenate([o[2] for o in outs])
        scale = (N ** 1.5) / math.sqrt(w)
        ac_arr = cs / scale
        at_arr = (cs + ls) / scale
        ac, se_ac = float(np.mean(ac_arr)), float(np.std(ac_arr) / math.sqrt(len(ac_arr)))
        at, se_at = float(np.mean(at_arr)), float(np.std(at_arr) / math.sqrt(len(at_arr)))
        mv, sv = float(np.mean(vers)), float(np.std(vers) / math.sqrt(len(vers)))
        print(f"E2E {mode:4s} N=2^{int(math.log2(N))} w={w} c1={c1:4.2f} c2={c2:4.2f} c3={c3:4.1f} | "
              f"vers={mv:6.1f}+/-{sv:4.1f} (v*w/N={mv*w/N:.4f}) | "
              f"alpha_col={ac:.4f}+/-{se_ac:.4f} | alpha_tot={at:.4f}+/-{se_at:.4f}")
        results.append({
            "mode": mode, "N": N, "w": w, "c1": c1, "c2": c2, "c3": c3, "n_runs": len(vers),
            "mean_versions": mv, "se_versions": sv, "versions_w_over_N": mv * w / N,
            "alpha_collect": ac, "se_alpha_collect": se_ac,
            "alpha_total": at, "se_alpha_total": se_at,
        })
    return results


if __name__ == "__main__":
    t0 = time.time()
    ra = run_exp_a()
    rb = run_exp_b()
    out_path = os.path.join(os.path.dirname(__file__), "vow_golden_results.json")
    with open(out_path, "w") as fp:
        json.dump({"exp_a_single_version": ra, "exp_b_end_to_end": rb, "elapsed_sec": time.time() - t0}, fp, indent=2)
    print(f"\nSaved results to {out_path} in {time.time() - t0:.1f}s")
