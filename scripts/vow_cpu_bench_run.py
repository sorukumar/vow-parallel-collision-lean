#!/usr/bin/env python3
"""
run_benchmarks.py — Controlled multi-core CPU benchmark orchestrator for
vow-parallel-collision-lean (Journal of Cryptology CPU benchmark appendix).

Runs interleaved trials across OW (vOW-99 ref & H&G tuned), SFP, and PRTL
(6-way cache-line packed radix-tree-list per Trimoska-Ionica-Dequen TCHES 2021):
  - Hardware & toolchain inventory + single-core function microbench
  - Exp 1 (N-scaling): N in {2^30, 2^34, 2^38, 2^40} on sha256 & siphash24 (DRAM-scale),
                       plus sha256x16 compute-bound regime
  - Exp 2 (Thread scaling): m in {1, 2, 4} pinned to dedicated physical cores 8-11
                            (taskset -c 8, 8-9, 8-11) and m in {8, 12} full CPU
                            across siphash24 (N=2^32, w=2^20) and sha256 (N=2^30, w=2^20)
  - Exp 3 (Equal-RAM 16 MiB): exact 16,777,216-byte budget for OW, SFP, PRTL (sha256, N=2^32)
  - Exp 4 (Locating modes & E2E): inline 64-crumb H&G vs FullBT (sha256, N=2^30, w=2^20)
                                  + end-to-end multi-version planted golden recovery (N=2^20, w=1024)

Enforces clean load discipline: waits in 30s steps up to 15 min for 1-min load <= 2.5
before full-CPU (8/12-thread) sweeps. Writes all raw trials + summary statistics to
vow_cpu_bench_results.json (atomic checkpoint after every experiment).
"""

from __future__ import annotations

import json
import math
import os
import platform
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = HERE / "vow_cpu_bench"
OUT_JSON = HERE / "vow_cpu_bench_results.json"


def get_loadavg() -> tuple[float, float, float]:
    return os.getloadavg()


def wait_for_quiet_load(threshold: float = 2.5, max_wait_sec: int = 900, step_sec: int = 30) -> dict:
    """Wait in step_sec increments up to max_wait_sec for 1-min loadavg <= threshold."""
    t0 = time.time()
    waited = 0
    initial = get_loadavg()[0]
    while True:
        l1, l5, l15 = get_loadavg()
        if l1 <= threshold:
            print(f"[LOAD] Clean load achieved: 1m={l1:.2f} <= {threshold:.2f} (waited {waited}s)", flush=True)
            return {"initial_1m": initial, "final_1m": l1, "waited_sec": waited, "clean": True}
        if waited >= max_wait_sec:
            print(f"[LOAD] WARNING: max wait {max_wait_sec}s reached; proceeding with 1m={l1:.2f}", flush=True)
            return {"initial_1m": initial, "final_1m": l1, "waited_sec": waited, "clean": False}
        print(f"[LOAD] 1m load={l1:.2f} > {threshold:.2f}; sleeping {step_sec}s ({waited}/{max_wait_sec}s)...", flush=True)
        time.sleep(step_sec)
        waited = int(time.time() - t0)


def collect_hardware_info() -> dict:
    info: dict = {
        "hostname": platform.node(),
        "kernel": platform.release(),
        "arch": platform.machine(),
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
    }
    try:
        lscpu_out = subprocess.check_output(["lscpu"], text=True)
        for line in lscpu_out.splitlines():
            if ":" not in line:
                continue
            k, v = [p.strip() for p in line.split(":", 1)]
            if k in (
                "Model name",
                "CPU(s)",
                "Thread(s) per core",
                "Core(s) per socket",
                "Socket(s)",
                "CPU max MHz",
                "CPU min MHz",
                "L1d",
                "L1i",
                "L2",
                "L3",
                "L1d cache",
                "L1i cache",
                "L2 cache",
                "L3 cache",
                "Flags",
            ):
                info[k] = v
    except Exception as e:
        info["lscpu_error"] = str(e)

    flags_str = info.get("Flags", "")
    flags_set = set(flags_str.split())
    info["key_flags"] = {
        "sha_ni": "sha_ni" in flags_set,
        "aes": "aes" in flags_set,
        "avx2": "avx2" in flags_set,
        "avx512f": "avx512f" in flags_set,
        "cx16": "cx16" in flags_set,
        "bmi2": "bmi2" in flags_set,
    }
    try:
        info["gxx_version"] = subprocess.check_output(["g++", "--version"], text=True).splitlines()[0]
    except Exception:
        pass
    try:
        info["openssl_version"] = subprocess.check_output(["openssl", "version"], text=True).strip()
    except Exception:
        pass
    try:
        mem_out = subprocess.check_output(["free", "-b"], text=True).splitlines()
        for line in mem_out:
            if line.startswith("Mem:"):
                info["ram_bytes"] = int(line.split()[1])
    except Exception:
        pass
    return info


def summarize_vals(xs: list[float]) -> dict:
    n = len(xs)
    if n == 0:
        return {}
    s = sorted(xs)
    mean = statistics.fmean(xs)
    sd = statistics.stdev(xs) if n > 1 else 0.0
    se = sd / math.sqrt(n) if n > 1 else 0.0
    med = statistics.median(s)
    if n >= 4:
        qs = statistics.quantiles(s, n=4, method="inclusive")
        q1, q3 = qs[0], qs[2]
    else:
        q1, q3 = s[0], s[-1]
    return {
        "n": n,
        "mean": mean,
        "sd": sd,
        "se": se,
        "median": med,
        "q1": q1,
        "q3": q3,
        "iqr": q3 - q1,
        "min": s[0],
        "max": s[-1],
    }


def summarize_group(trials: list[dict], meta: dict) -> dict:
    keys = [
        "wall_total_sec",
        "wall_phase1_sec",
        "wall_sort_sec",
        "wall_phase2_sec",
        "collect_evals",
        "locate_evals_inline",
        "locate_evals_full",
        "table_writes",
        "table_probes",
        "dp_matches",
        "tot_cols",
        "dist_cols",
        "robins",
        "tot_per_w",
        "dist_per_w",
        "alpha_collect",
        "alpha_inline_total",
        "alpha_full_bt_total",
        "implied_gold_wall_sec",
        "wall_per_dist_us",
    ]
    summary = dict(meta)
    summary["w_effective"] = trials[0]["w_effective"]
    summary["memory_bytes"] = trials[0]["memory_bytes"]
    summary["bytes_per_entry"] = trials[0]["bytes_per_entry"]
    summary["d_dp"] = trials[0]["d_dp"]
    summary["K_trails"] = trials[0]["K_trails"]
    summary["L_max"] = trials[0]["L_max"]
    summary["c3_used"] = trials[0]["c3_used"]
    summary["verify_failures_total"] = sum(int(t["verify_failures"]) for t in trials)
    summary["stats"] = {k: summarize_vals([float(t[k]) for t in trials]) for k in keys}
    # Effective throughput: collect_evals / wall_total_sec (in Mevals/s)
    mevals_s = [float(t["collect_evals"]) / (float(t["wall_total_sec"]) * 1e6) for t in trials]
    summary["stats"]["collect_mevals_per_sec"] = summarize_vals(mevals_s)
    # Empirical kappa when inline locating was active
    if trials[0]["locate"] == "hg_crumbs":
        # Compare against full_bt evals? Note full_bt wasn't run in hg_crumbs; record inline loc / collect
        loc_frac = [
            float(t["locate_evals_inline"]) / float(t["collect_evals"] + t["locate_evals_inline"])
            for t in trials
        ]
        summary["stats"]["inline_locate_frac"] = summarize_vals(loc_frac)
    summary["trials"] = trials
    return summary


def taskset_prefix(threads: int, pin_dedicated: bool) -> list[str]:
    # Physical cores 0..5 map to logical CPUs 0..5 (thread 0) and 6..11 (thread 1).
    # Always pass an explicit taskset mask so any inherited affinity (e.g. 8-11)
    # never restricts 6/8/12-thread full-CPU scaling runs.
    if pin_dedicated:
        if threads == 1:
            return ["taskset", "-c", "8"]
        if threads == 2:
            return ["taskset", "-c", "8,9"]
        if threads == 4:
            return ["taskset", "-c", "8-11"]
        if threads == 6:
            return ["taskset", "-c", "0-5"]
    return ["taskset", "-c", "0-11"]


def run_interleaved_group(
    group_name: str,
    variants: list[dict],
    func: str,
    locate: str,
    n_bits: int,
    threads: int,
    n_trials: int,
    base_seed: int,
    pin_dedicated: bool = False,
    verify: bool = True,
) -> list[dict]:
    """Run n_trials round-robin interleaved across variants (rotated order per trial)."""
    load_before = get_loadavg()[0]
    ts_pref = taskset_prefix(threads, pin_dedicated)
    per_variant: dict[str, list[dict]] = {v["label"]: [] for v in variants}

    for tr in range(n_trials):
        seed = base_seed + tr * 1009
        # Rotate execution order across trials to cancel drift
        order = variants[tr % len(variants):] + variants[:tr % len(variants)]
        for v in order:
            cmd = ts_pref + [
                str(BIN),
                "--disc", v["disc"],
                "--func", func,
                "--locate", locate,
                "--n-bits", str(n_bits),
                "--w", str(v["w"]),
                "--c1", f"{v['c1']:.6f}",
                "--beta", f"{v['beta']:.6f}",
                "--c3", f"{v['c3']:.6f}",
                "--threads", str(threads),
                "--seed", str(seed),
                "--version", "1",
                "--trials", "1",
            ]
            if not verify:
                cmd.append("--no-verify")
            out = subprocess.check_output(cmd, text=True).strip()
            rec = json.loads(out)
            rec["load_1m_after"] = get_loadavg()[0]
            per_variant[v["label"]].append(rec)

    load_after = get_loadavg()[0]
    results = []
    for v in variants:
        meta = {
            "group": group_name,
            "label": v["label"],
            "disc": v["disc"],
            "func": func,
            "locate": locate,
            "n_bits": n_bits,
            "w_requested": v["w"],
            "c1": v["c1"],
            "beta": v["beta"],
            "threads": threads,
            "pinned": pin_dedicated,
            "pin_cpus": ts_pref[2] if ts_pref else "0-11",
            "load_1m_before": load_before,
            "load_1m_after": load_after,
        }
        s = summarize_group(per_variant[v["label"]], meta)
        results.append(s)
        st = s["stats"]
        print(
            f"  [{group_name}] {v['label']:10s} N=2^{n_bits} w={s['w_effective']:7d} t={threads:2d} {func:9s} "
            f"| wall={st['wall_total_sec']['median']:.3f}s (IQR {st['wall_total_sec']['iqr']:.3f}s) "
            f"| a_col={st['alpha_collect']['mean']:.4f}+/-{st['alpha_collect']['se']:.4f} "
            f"| us/dist={st['wall_per_dist_us']['median']:.3f} "
            f"| Meval/s={st['collect_mevals_per_sec']['median']:.1f} "
            f"| fail={s['verify_failures_total']}",
            flush=True,
        )
    return results


def run_e2e_group(variants: list[dict], func: str, locate: str, n_bits: int, threads: int,
                  n_runs: int, base_seed: int, pin_dedicated: bool = True) -> list[dict]:
    load_before = get_loadavg()[0]
    ts_pref = taskset_prefix(threads, pin_dedicated)
    per_v: dict[str, list[dict]] = {v["label"]: [] for v in variants}
    for r in range(n_runs):
        seed = base_seed + r * 7919
        order = variants[r % len(variants):] + variants[:r % len(variants)]
        for v in order:
            cmd = ts_pref + [
                str(BIN), "--e2e",
                "--disc", v["disc"],
                "--func", func,
                "--locate", locate,
                "--n-bits", str(n_bits),
                "--w", str(v["w"]),
                "--c1", f"{v['c1']:.6f}",
                "--beta", f"{v['beta']:.6f}",
                "--c3", f"{v['c3']:.6f}",
                "--threads", str(threads),
                "--seed", str(seed),
                "--trials", "1",
            ]
            out = subprocess.check_output(cmd, text=True).strip()
            per_v[v["label"]].append(json.loads(out))
    load_after = get_loadavg()[0]
    out_list = []
    for v in variants:
        rows = per_v[v["label"]]
        rec = {
            "group": "exp4_e2e_planted",
            "label": v["label"],
            "disc": v["disc"],
            "func": func,
            "locate": locate,
            "n_bits": n_bits,
            "w_requested": v["w"],
            "w_effective": rows[0]["w_effective"],
            "memory_bytes": rows[0]["memory_bytes"],
            "c1": v["c1"],
            "beta": v["beta"],
            "threads": threads,
            "load_1m_before": load_before,
            "load_1m_after": load_after,
            "all_found": all(x["found"] for x in rows),
            "stats": {
                k: summarize_vals([float(x[k]) for x in rows])
                for k in ["versions_run", "collect_evals", "locate_evals", "wall_sec", "alpha_collect", "alpha_total"]
            },
            "trials": rows,
        }
        out_list.append(rec)
        st = rec["stats"]
        print(
            f"  [E2E] {v['label']:10s} N=2^{n_bits} w={rec['w_effective']} t={threads} n={n_runs} "
            f"| vers={st['versions_run']['mean']:.1f}+/-{st['versions_run']['se']:.1f} "
            f"| a_col={st['alpha_collect']['mean']:.3f}+/-{st['alpha_collect']['se']:.3f} "
            f"| a_tot={st['alpha_total']['mean']:.3f}+/-{st['alpha_total']['se']:.3f} "
            f"| wall={st['wall_sec']['mean']:.3f}s",
            flush=True,
        )
    return out_list


def save_json(payload: dict) -> None:
    tmp = OUT_JSON.with_suffix(".json.tmp")
    with open(tmp, "w") as fp:
        json.dump(payload, fp, indent=2)
    os.replace(tmp, OUT_JSON)


def std_variants(w: int) -> list[dict]:
    return [
        {"label": "OW-99",   "disc": "OW",   "w": w, "c1": 2.25, "beta": 10.0, "c3": 20.0},
        {"label": "OW-HG",   "disc": "OW",   "w": w, "c1": 1.60, "beta":  8.0, "c3": 20.0},
        {"label": "SFP-HG",  "disc": "SFP",  "w": w, "c1": 1.07, "beta":  2.2, "c3": -1.0},
        {"label": "PRTL-HG", "disc": "PRTL", "w": w, "c1": 1.25, "beta":  4.5, "c3": 20.0},
    ]


def main() -> None:
    t_suite_start = time.time()
    payload: dict = {
        "schema_version": 1,
        "hardware": collect_hardware_info(),
        "selftest_summary": {},
        "microbench": [],
        "load_waits": {},
        "exp2_thread_scaling": [],
        "exp1_n_scaling": [],
        "exp3_equal_ram_16mib": [],
        "exp4_locate_modes": [],
        "exp4_e2e_planted": [],
    }

    print("=== 0. Hardware & Single-Core Microbenchmark (core 8) ===", flush=True)
    # Wait briefly if load is very high before starting even 1-4 core sweeps, or run pinned 1-4 first!
    # Check load first:
    l1_init = get_loadavg()[0]
    print(f"Initial 1-min load: {l1_init:.2f}", flush=True)

    # Wait for clean load before ANY timing so even 1-4 core runs have zero turbo/SMT contention!
    payload["load_waits"]["pre_suite"] = wait_for_quiet_load(threshold=2.5, max_wait_sec=900, step_sec=30)

    # Record selftest provenance
    st_out = subprocess.check_output(["taskset", "-c", "8-11", str(BIN), "--selftest"], text=True)
    payload["selftest_summary"] = {
        "passed": "=== ALL SELFTESTS PASSED ===" in st_out,
        "lines": [ln.strip() for ln in st_out.strip().splitlines()],
    }

    # Single-core raw function microbenchmark on dedicated core 8
    mb_out = subprocess.check_output(["taskset", "-c", "8", str(BIN), "--microbench"], text=True)
    for line in mb_out.strip().splitlines():
        rec = json.loads(line)
        payload["microbench"].append(rec)
        print(f"  microbench {rec['func']:10s}: {rec['ns_per_eval']:.3f} ns/eval ({rec['mevals_per_sec']:.2f} Mevals/s)", flush=True)
    save_json(payload)

    # ------------------------------------------------------------------
    # EXP 2A & 2B: Thread scaling on dedicated physical cores 1,2,4 (8-11),
    #              6 physical cores (0-5), and full 8,12 SMT threads (0-11)!
    # ------------------------------------------------------------------
    print("\n=== EXP 2A: Thread Scaling — siphash24 (N=2^32, w=2^20, >L3 DRAM, 5 trials) ===", flush=True)
    for t in [1, 2, 4, 6, 8, 12]:
        res = run_interleaved_group(
            group_name=f"thread_scale_siphash24_t{t}",
            variants=std_variants(1 << 20),
            func="siphash24",
            locate="deferred",
            n_bits=32,
            threads=t,
            n_trials=5,
            base_seed=100000 + t * 37,
            pin_dedicated=(t <= 6),
            verify=True,
        )
        payload["exp2_thread_scaling"].extend(res)
        save_json(payload)

    print("\n=== EXP 2B: Thread Scaling — sha256 (N=2^30, w=2^20, >L3 DRAM, 5 trials) ===", flush=True)
    for t in [1, 2, 4, 6, 8, 12]:
        res = run_interleaved_group(
            group_name=f"thread_scale_sha256_t{t}",
            variants=std_variants(1 << 20),
            func="sha256",
            locate="deferred",
            n_bits=30,
            threads=t,
            n_trials=5,
            base_seed=200000 + t * 53,
            pin_dedicated=(t <= 6),
            verify=True,
        )
        payload["exp2_thread_scaling"].extend(res)
        save_json(payload)

    # ------------------------------------------------------------------
    # EXP 1: Scale Sweep N in {2^30, 2^34, 2^38, 2^40} at 12 threads
    #        across sha256, siphash24 (full w=2^20 DRAM!), and sha256x16
    # ------------------------------------------------------------------
    print("\n=== EXP 1A: N-Scaling — sha256 (N=2^30..2^40, 12 threads, 5 trials) ===", flush=True)
    # Note: N=2^30, w=2^20, 12t was just run in EXP 2B; run N=2^34, 2^38, 2^40 here!
    sha_n_configs = [
        (34, 1 << 20, 5),  # 16.8 MiB DRAM (>2x L3), 1/theta ~ 120
        (38, 1 << 16, 5),  # 65K slots, 1/theta ~ 1915 (deep compute regime)
        (40, 1 << 14, 5),  # 16K slots, 1/theta ~ 7650 (cryptographic trail length)
    ]
    for nb, w_val, ntr in sha_n_configs:
        res = run_interleaved_group(
            group_name=f"n_scale_sha256_N{nb}",
            variants=std_variants(w_val),
            func="sha256",
            locate="deferred",
            n_bits=nb,
            threads=12,
            n_trials=ntr,
            base_seed=300000 + nb * 131,
            pin_dedicated=False,
            verify=True,
        )
        payload["exp1_n_scaling"].extend(res)
        save_json(payload)

    print("\n=== EXP 1B: N-Scaling — siphash24 DRAM-scale (N=2^30..2^40, w=2^20 fixed!, 12 threads) ===", flush=True)
    sip_n_configs = [
        (30, 1 << 20, 7),
        (34, 1 << 20, 5),
        (38, 1 << 20, 5),
        (40, 1 << 20, 5),
    ]
    for nb, w_val, ntr in sip_n_configs:
        res = run_interleaved_group(
            group_name=f"n_scale_siphash24_N{nb}",
            variants=std_variants(w_val),
            func="siphash24",
            locate="deferred",
            n_bits=nb,
            threads=12,
            n_trials=ntr,
            base_seed=400000 + nb * 149,
            pin_dedicated=False,
            verify=True,
        )
        payload["exp1_n_scaling"].extend(res)
        save_json(payload)

    print("\n=== EXP 1C: Compute-Bound Crypto Oracle — sha256x16 (N=2^30, w=2^14, 12 threads, 5 trials) ===", flush=True)
    res_x16 = run_interleaved_group(
        group_name="oracle_sha256x16_N30",
        variants=std_variants(1 << 14),
        func="sha256x16",
        locate="deferred",
        n_bits=30,
        threads=12,
        n_trials=5,
        base_seed=450000,
        pin_dedicated=False,
        verify=True,
    )
    payload["exp1_n_scaling"].extend(res_x16)
    save_json(payload)

    # ------------------------------------------------------------------
    # EXP 3: Exact Equal-Byte-Budget Comparison (B = 16 MiB = 16,777,216 B)
    # ------------------------------------------------------------------
    print("\n=== EXP 3: Equal-RAM Budget (B = 16 MiB fixed, sha256, N=2^32, 12 threads, 7 trials) ===", flush=True)
    B_BYTES = 16 * 1024 * 1024  # 16,777,216 bytes (> 2x L3 cache)
    # OW: 16.0 B/entry -> w = 1,048,576 (exact 16,777,216 B)
    # SFP: 12 B/entry + 4*(R+1) B dir (R=2^18=262144 -> dir=1,048,580 B) -> w = floor((B - 1048580)/12) = 1,310,719 (16,777,208 B)
    # PRTL: 64 B / 6 entries = 10.6667 B/entry -> 262,144 buckets * 6 = 1,572,864 entries (exact 16,777,216 B)
    w_ow_16m = B_BYTES // 16
    w_sfp_16m = (B_BYTES - 4 * ((1 << 18) + 1)) // 12
    w_prtl_16m = (B_BYTES // 64) * 6
    eq_ram_variants = [
        {"label": "OW-99",   "disc": "OW",   "w": w_ow_16m,   "c1": 2.25, "beta": 10.0, "c3": 20.0},
        {"label": "OW-HG",   "disc": "OW",   "w": w_ow_16m,   "c1": 1.60, "beta":  8.0, "c3": 20.0},
        {"label": "SFP-HG",  "disc": "SFP",  "w": w_sfp_16m,  "c1": 1.07, "beta":  2.2, "c3": -1.0},
        {"label": "PRTL-HG", "disc": "PRTL", "w": w_prtl_16m, "c1": 1.25, "beta":  4.5, "c3": 20.0},
    ]
    res_eq = run_interleaved_group(
        group_name="equal_ram_16mib_sha256_N32",
        variants=eq_ram_variants,
        func="sha256",
        locate="deferred",
        n_bits=32,
        threads=12,
        n_trials=7,
        base_seed=500000,
        pin_dedicated=False,
        verify=True,
    )
    payload["exp3_equal_ram_16mib"].extend(res_eq)
    save_json(payload)

    # ------------------------------------------------------------------
    # EXP 4A: Inline Locating Regimes (Real 64-crumb H&G vs FullBT)
    #         on sha256, N=2^30, w=2^20, 12 threads, 5 trials
    # ------------------------------------------------------------------
    print("\n=== EXP 4A: Inline Real 64-Crumb H&G & FullBT (sha256, N=2^30, w=2^20, 12t, 5 trials) ===", flush=True)
    hg_variants = [
        {"label": "OW-99",      "disc": "OW",   "w": 1 << 20, "c1": 2.25, "beta": 10.0, "c3": 20.0},
        {"label": "OW-HG54",    "disc": "OW",   "w": 1 << 20, "c1": 2.00, "beta":  9.5, "c3": 20.0},
        {"label": "SFP-HG54",   "disc": "SFP",  "w": 1 << 20, "c1": 1.89, "beta":  2.62, "c3": -1.0},
        {"label": "PRTL-HG54",  "disc": "PRTL", "w": 1 << 20, "c1": 2.15, "beta":  6.0, "c3": 20.0},
    ]
    res_hg = run_interleaved_group(
        group_name="locate_hg_crumbs_sha256_N30",
        variants=hg_variants,
        func="sha256",
        locate="hg_crumbs",
        n_bits=30,
        threads=12,
        n_trials=5,
        base_seed=600000,
        pin_dedicated=False,
        verify=True,
    )
    payload["exp4_locate_modes"].extend(res_hg)
    save_json(payload)

    bt_variants = [
        {"label": "OW-BT",   "disc": "OW",   "w": 1 << 20, "c1": 2.25, "beta": 10.0, "c3": 20.0},
        {"label": "SFP-BT",  "disc": "SFP",  "w": 1 << 20, "c1": 2.24, "beta":  2.83, "c3": -1.0},
        {"label": "PRTL-BT", "disc": "PRTL", "w": 1 << 20, "c1": 2.40, "beta":  6.0, "c3": 20.0},
    ]
    res_bt = run_interleaved_group(
        group_name="locate_full_bt_sha256_N30",
        variants=bt_variants,
        func="sha256",
        locate="full_bt",
        n_bits=30,
        threads=12,
        n_trials=5,
        base_seed=650000,
        pin_dedicated=False,
        verify=True,
    )
    payload["exp4_locate_modes"].extend(res_bt)
    save_json(payload)

    # ------------------------------------------------------------------
    # EXP 4B: End-to-End Multi-Version Planted Golden-Collision Recovery
    #         (sha256, N=2^20, w=1024, 4 dedicated physical cores, 24 targets)
    # ------------------------------------------------------------------
    print("\n=== EXP 4B: End-to-End Planted Golden-Collision Recovery (sha256, N=2^20, w=1024, 4t, 24 runs) ===", flush=True)
    e2e_variants = [
        {"label": "OW-HG54",   "disc": "OW",   "w": 1024, "c1": 2.00, "beta": 9.5,  "c3": 20.0},
        {"label": "SFP-HG54",  "disc": "SFP",  "w": 1024, "c1": 1.89, "beta": 2.62, "c3": -1.0},
        {"label": "PRTL-HG54", "disc": "PRTL", "w": 1024, "c1": 2.15, "beta": 6.0,  "c3": 20.0},
    ]
    res_e2e = run_e2e_group(
        variants=e2e_variants,
        func="sha256",
        locate="hg_crumbs",
        n_bits=20,
        threads=4,
        n_runs=24,
        base_seed=700000,
        pin_dedicated=True,
    )
    payload["exp4_e2e_planted"] = res_e2e
    payload["total_elapsed_sec"] = time.time() - t_suite_start
    save_json(payload)
    print(f"\n=== BENCHMARK SUITE COMPLETE in {payload['total_elapsed_sec']:.1f}s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
