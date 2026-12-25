#!/usr/bin/env python3
"""
vow_theory_check.py — Exact symbolic (SymPy), exact finite-N brute-force combinatorial,
microscopic distributional, exact 1-D Fubini/hazard quadrature (scipy.integrate.quad),
and 4-D continuum Monte-Carlo cross-checks for our rigorous van Oorschot-Wiener (1999)
parallel single-collision & golden-collision theory.

Methodological provenance:
  - Part 1: Exact rational brute force over finite random mappings (fractions.Fraction).
  - Part 2: Exact SymPy symbolic proofs and closed-form SFP optimization (exact algebra).
  - Part 3: Direct microscopic validation on true uniform random mappings (Step-1 DP basin
            second moment, Inverse-Gaussian slot traffic, chi^2_1 side tree, fresh-map p_trap).
  - Part 4A: Exact 1-D adaptive quadrature (scipy.integrate.quad) of hazardWallTime vs
             vow_single_dp_results.json.
  - Part 4B/C/D: Exact 1-D Fubini adaptive quadrature (scipy.integrate.quad) for OW/KF
                 total collisions, locate work, locate fraction, and naive mean-field (R=1);
                 exact closed form for SFP; and 4-D continuum Monte-Carlo evaluation (fixed
                 seed, explicit M and standard error +/- SE) for OW/KF/FIFO distinct-collision
                 yield, two-stage (CRN grid + independent high-M unbiased) optimization across
                 all four disciplines, and kappa = 0.15 crumb-cost comparison.
"""

import itertools
import json
import math
import os
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy import integrate, optimize
from scipy.stats import invgauss, ks_1samp, poisson
from scipy.special import erfcx, gamma as sp_gamma


# ==============================================================================
# PART 1: EXACT FINITE-N BRUTE-FORCE COMBINATORIAL VERIFICATION (ZERO APPROX!)
# ==============================================================================
def verify_exact_finite_N_identities():
    print("=" * 100)
    print("PART 1: EXACT FINITE-N CAYLEY-ABEL & DEFERRED-DECISIONS IDENTITIES (BRUTE FORCE OVER ALL N^N MAPS)")
    print("=" * 100)
    checks = {}

    # Check 1A: Exact non-DP ancestor tree size law for ALL f: [N] -> [N] with D = {0..d-1}, fixed u = d not in D
    for N, d in [(5, 1), (5, 2), (6, 2), (6, 3)]:
        M = N - d
        u = d  # fixed non-DP vertex
        counts = [0] * (M + 1)
        total_maps = N ** N
        # To compute T_nonDP(u), f(u) doesn't matter; loop over all N^(N-1) assignments of f on [N]\{u}
        # Even simpler: f on non-DP vertices except u is N^(M-1), DP vertices don't affect T_nonDP(u)!
        non_dp_others = [x for x in range(d, N) if x != u]
        total_sub = N ** (M - 1)
        for vals in itertools.product(range(N), repeat=M - 1):
            # Build reverse adjacency among non-DP vertices
            rev = {x: [] for x in range(d, N)}
            for src, dst in zip(non_dp_others, vals):
                if dst >= d:
                    rev[dst].append(src)
            # BFS backward from u
            stack = [u]
            visited = {u}
            while stack:
                cur = stack.pop()
                for prev in rev[cur]:
                    if prev not in visited:
                        visited.add(prev)
                        stack.append(prev)
            counts[len(visited)] += 1

        max_err = Fraction(0)
        for k in range(1, M + 1):
            emp_p = Fraction(counts[k], total_sub)
            # Exact Cayley-Abel formula: C(M-1, k-1) * k^(k-2) * (N-k)^(M-k) / N^(M-1)
            # Note for k=1: k^(k-2) = 1^(-1) = 1. Use exact integer arithmetic:
            trees_k = 1 if k == 1 else k ** (k - 2)
            exact_p = Fraction(math.comb(M - 1, k - 1) * trees_k * ((N - k) ** (M - k)), total_sub)
            err = abs(emp_p - exact_p)
            if err > max_err:
                max_err = err
        print(f"  [Cayley-Abel single tree] N={N}, d={d}, M={M} (checked {total_sub} configs): max exact rational err = {max_err}")
        assert max_err == 0, f"Mismatch for N={N}, d={d}: {max_err}"
        checks[f"single_tree_N{N}_d{d}"] = "EXACT_ZERO_ERR"

    # Check 1B: Exact joint (|T(u*)|, |T(v*)|) when u*=d, v*=d+1, f(u*)=f(v*)=y* in D (so y*=0 in D)!
    for N, d in [(5, 1), (6, 2), (6, 3)]:
        M = N - d
        u, v = d, d + 1
        others = [x for x in range(d, N) if x not in (u, v)]
        total_sub = N ** (M - 2)
        joint = {}
        for vals in itertools.product(range(N), repeat=M - 2):
            rev = {x: [] for x in range(d, N)}
            for src, dst in zip(others, vals):
                if dst >= d:
                    rev[dst].append(src)
            def bfs_size(root):
                st = [root]
                vis = {root}
                while st:
                    c = st.pop()
                    for p in rev[c]:
                        if p not in vis:
                            vis.add(p)
                            st.append(p)
                return len(vis)
            k1, k2 = bfs_size(u), bfs_size(v)
            joint[(k1, k2)] = joint.get((k1, k2), 0) + 1
        max_err = Fraction(0)
        for k1 in range(1, M):
            for k2 in range(1, M - k1 + 1):
                emp_p = Fraction(joint.get((k1, k2), 0), total_sub)
                t1 = 1 if k1 == 1 else k1 ** (k1 - 2)
                t2 = 1 if k2 == 1 else k2 ** (k2 - 2)
                multinom = math.factorial(M - 2) // (math.factorial(k1 - 1) * math.factorial(k2 - 1) * math.factorial(M - k1 - k2))
                exact_p = Fraction(multinom * t1 * t2 * ((N - k1 - k2) ** (M - k1 - k2)), total_sub)
                err = abs(emp_p - exact_p)
                if err > max_err:
                    max_err = err
        print(f"  [Cayley-Abel joint pair]  N={N}, d={d}, M={M} (checked {total_sub} configs): max exact rational err = {max_err}")
        assert max_err == 0, f"Joint mismatch for N={N}, d={d}: {max_err}"
        checks[f"joint_pair_N{N}_d{d}"] = "EXACT_ZERO_ERR"

    # Check 1C: Exact non-DP cycle trapping p_trap(N, d) over ALL N^N maps for N=5, d in {1,2,3}
    N = 5
    for d in [1, 2, 3]:
        trapped_count = 0
        total_pairs = (N ** N) * N  # (f, x0)
        for vals in itertools.product(range(N), repeat=N):
            for x0 in range(N):
                x = x0
                seen = {x0}
                while True:
                    x = vals[x]
                    if x < d:
                        break
                    if x in seen:
                        trapped_count += 1
                        break
                    seen.add(x)
        emp_p = Fraction(trapped_count, total_pairs)
        # Exact deferred-decisions rational formula:
        # Case A (x0 >= d, prob (N-d)/N): sum_{k=1}^{N-d} prod_{j=1}^{k-1} ((N-d-j)/N) * (k/N)
        p_A = Fraction(0)
        surv = Fraction(1)
        for k in range(1, N - d + 1):
            p_A += surv * Fraction(k, N)
            surv *= Fraction(N - d - k, N)
        # Case B (x0 < d, prob d/N): step 1 hits D (incl x0) w.p. d/N, fresh non-DP w.p. (N-d)/N;
        # at step k >= 2 hits {x1..x_{k-1}} w.p. (k-1)/N, fresh non-DP w.p. (N-d-(k-1))/N
        p_B = Fraction(0)
        surv = Fraction(1)
        for k in range(1, N - d + 2):
            p_B += surv * Fraction(k - 1, N)
            surv *= Fraction(N - d - k + 1, N)
        exact_p = Fraction(N - d, N) * p_A + Fraction(d, N) * p_B
        assert emp_p == exact_p, f"p_trap mismatch N={N}, d={d}: {emp_p} vs {exact_p}"
        print(f"  [Deferred-dec p_trap]     N={N}, d={d} (all {total_pairs} pairs): exact={exact_p} == emp={emp_p} (EXACT!)")
        checks[f"p_trap_N{N}_d{d}"] = str(exact_p)

    return checks


# ==============================================================================
# PART 2: SYMPY SYMBOLIC PROOFS OF CLOSED-FORM THEOREMS
# ==============================================================================
def verify_symbolic_theorems():
    print("\n" + "=" * 100)
    print("PART 2: SYMPY SYMBOLIC VERIFICATION OF CLOSED-FORM IDENTITIES & EXACT OPTIMA")
    print("=" * 100)
    res = {}

    # 2A: Pure Fill-w (beta=1) exact algebraic minimum: 3*sqrt(6)/4 at c1 = sqrt(2/3)
    x = sp.Symbol("x", positive=True)  # x = 1 / c1^2
    u = sp.Symbol("u", positive=True)  # u = sqrt(1 + 2x) > 1
    alpha_x = x ** sp.Rational(3, 2) / (sp.sqrt(1 + 2 * x) - 1) ** 2
    dalpha = sp.simplify(sp.diff(alpha_x, x))
    sols = sp.solve(sp.Eq(dalpha, 0), x)
    assert sols == [sp.Rational(3, 2)], f"Unexpected critical point: {sols}"
    alpha_min = sp.simplify(alpha_x.subs(x, sp.Rational(3, 2)))
    c1_opt = sp.simplify(1 / sp.sqrt(sp.Rational(3, 2)))
    assert sp.simplify(alpha_min - 3 * sp.sqrt(6) / 4) == 0
    print(f"  [Pure Fill-w (beta=1)]    Exact min alpha_collect = {alpha_min} = {float(alpha_min):.8f} at c1* = {c1_opt} = {float(c1_opt):.8f}")
    res["pure_fill_w_min"] = {"exact": str(alpha_min), "float": float(alpha_min), "c1_opt": str(c1_opt)}

    # 2B: Parallel single-collision hazard integral Lambda(t)
    m, N_s, th, t, s = sp.symbols("m N theta t s", positive=True)
    Lam = sp.simplify(sp.integrate((m ** 2 * s / N_s) * (1 - sp.exp(-th * (t - s))), (s, 0, t)))
    expected_Lam = (m ** 2 / N_s) * (t ** 2 / 2 - t / th + (1 - sp.exp(-th * t)) / th ** 2)
    assert sp.simplify(Lam - expected_Lam) == 0
    Lam_series = sp.series(Lam, th, 0, 2).removeO()
    assert sp.simplify(Lam_series - m ** 2 * th * t ** 3 / (6 * N_s)) == 0
    print(f"  [Parallel Hazard Lam(t)]  Exact integral verified: Lam(t) = {expected_Lam}")
    print(f"  [High-m cubic asymptote]  Lam(t) = {Lam_series} + O(theta^2)  =>  E[T_wall] ~ Gamma(4/3)*(6N/(theta*m^2))^(1/3)")
    res["parallel_hazard"] = {"exact": str(expected_Lam), "small_theta_t": str(Lam_series)}

    # 2C: Exact Static Fill-w-then-Probe optimization over (c1, beta)
    def sfp_obj_collect(params):
        c1, beta = params
        if c1 <= 0.05 or beta < 1.0:
            return 1e9
        p1 = math.sqrt(1.0 + 2.0 / c1 ** 2) - 1.0
        pb = math.sqrt(1.0 + 2.0 * beta / c1 ** 2) - 1.0
        dist_w = 0.5 * c1 ** 2 * (2.0 * p1 * pb - p1 ** 2)
        return (beta / c1) / (2.0 * dist_w)

    def sfp_obj_total(params):
        c1, beta = params
        if c1 <= 0.05 or beta < 1.0:
            return 1e9
        p1 = math.sqrt(1.0 + 2.0 / c1 ** 2) - 1.0
        pb = math.sqrt(1.0 + 2.0 * beta / c1 ** 2) - 1.0
        dist_w = 0.5 * c1 ** 2 * (2.0 * p1 * pb - p1 ** 2)
        return (beta / c1 + 2.0 * (beta - 0.5) / c1 ** 3) / (2.0 * dist_w)

    def sfp_obj_k15(params):
        c1, beta = params
        if c1 <= 0.05 or beta < 1.0:
            return 1e9
        p1 = math.sqrt(1.0 + 2.0 / c1 ** 2) - 1.0
        pb = math.sqrt(1.0 + 2.0 * beta / c1 ** 2) - 1.0
        dist_w = 0.5 * c1 ** 2 * (2.0 * p1 * pb - p1 ** 2)
        return (beta / c1 + 0.15 * 2.0 * (beta - 0.5) / c1 ** 3) / (2.0 * dist_w)

    opt_c = optimize.minimize(sfp_obj_collect, [1.07, 2.20], method="Nelder-Mead",
                              options={"xatol": 1e-10, "fatol": 1e-12})
    opt_t = optimize.minimize(sfp_obj_total, [2.25, 2.85], method="Nelder-Mead",
                              options={"xatol": 1e-10, "fatol": 1e-12})
    opt_k15 = optimize.minimize(sfp_obj_k15, [1.43, 2.38], method="Nelder-Mead",
                                options={"xatol": 1e-10, "fatol": 1e-12})
    print(f"  [SFP Global Opt Collect]  alpha_col* = {opt_c.fun:.8f} at c1* = {opt_c.x[0]:.6f}, beta* = {opt_c.x[1]:.6f}")
    print(f"  [SFP Global Opt Total]    alpha_tot* = {opt_t.fun:.8f} at c1* = {opt_t.x[0]:.6f}, beta* = {opt_t.x[1]:.6f}")
    print(f"  [SFP Global Opt k=0.15]   alpha_k15* = {opt_k15.fun:.8f} at c1* = {opt_k15.x[0]:.6f}, beta* = {opt_k15.x[1]:.6f}")
    res["sfp_opt_collect"] = {"alpha": float(opt_c.fun), "c1": float(opt_c.x[0]), "beta": float(opt_c.x[1])}
    res["sfp_opt_total"] = {"alpha": float(opt_t.fun), "c1": float(opt_t.x[0]), "beta": float(opt_t.x[1])}
    res["sfp_opt_k15"] = {"alpha": float(opt_k15.fun), "c1": float(opt_k15.x[0]), "beta": float(opt_k15.x[1])}

    return res


# ==============================================================================
# PART 3: MICROSCOPIC LAW VERIFICATION ON TRUE RANDOM MAPPINGS
#   (Inverse Gaussian slot traffic R_other ~ IG(1, c1^2) & T_side ~ chi2(1))
# ==============================================================================
def verify_microscopic_laws():
    print("\n" + "=" * 100)
    print("PART 3: DIRECT VERIFICATION OF INVERSE-GAUSSIAN SLOT TRAFFIC & CHI2(1) SIDE-TREE ON TRUE RANDOM MAPS")
    print("=" * 100)
    rng = np.random.default_rng(2026)

    # 3A: Measure slot traffic R_s = (w/N) * sum_{d in slot s} |T(d)| on true random maps!
    N = 2**18
    w = 256
    c1 = 2.25
    theta = c1 * math.sqrt(w / N)
    n_dp = int(round(theta * N))
    th_eff = n_dp / N
    c1_eff = th_eff / math.sqrt(w / N)
    slot_rates = []
    basin_sizes = []
    n_maps = 25
    for _ in range(n_maps):
        f = rng.integers(0, N, size=N, dtype=np.int32)
        # Find DP destination for every vertex x in [0..N-1]
        dest = np.full(N, -2, dtype=np.int32)
        for x0 in range(N):
            if dest[x0] != -2:
                continue
            path = []
            seen = {}
            x = x0
            while True:
                if dest[x] != -2:
                    d_hit = dest[x]
                    break
                if x in seen:
                    d_hit = -1
                    break
                seen[x] = len(path)
                path.append(x)
                nx = int(f[x])
                if nx < n_dp:
                    d_hit = nx
                    break
                x = nx
            for v in path:
                dest[v] = d_hit
        valid = dest >= 0
        # Step-1 DP basin sizes S_d (for exact second moment E[S_d^2] = (1 + 2*th - th^2)/th^3)
        dp_counts = np.bincount(dest[valid], minlength=n_dp)
        basin_sizes.append(dp_counts)
        # Hash slot = dest % w
        slots = dest[valid] % w
        counts = np.bincount(slots, minlength=w)
        slot_rates.append(counts * (w / N))
    all_basins = np.concatenate(basin_sizes).astype(np.float64)
    basin_e2_emp = float(np.mean(all_basins ** 2) * (th_eff ** 3))
    basin_e2_se = float(np.std(all_basins ** 2, ddof=1) / math.sqrt(len(all_basins)) * (th_eff ** 3))
    basin_e2_theory = 1.0 + 2.0 * th_eff - th_eff ** 2
    print(f"  [Step-1 DP Basin E[S_d^2]*theta^3] N=2^18, w={w}, theta={th_eff:.5f} ({len(all_basins)} basins across {n_maps} maps):")
    print(f"    emp={basin_e2_emp:.4f} +/- {basin_e2_se:.4f} vs exact theory (1+2*th-th^2)={basin_e2_theory:.4f}")
    R_emp = np.concatenate(slot_rates)
    ig_shape = c1_eff ** 2
    ks = ks_1samp(R_emp, lambda x: invgauss.cdf(x, mu=1.0 / ig_shape, scale=ig_shape))
    # Also compare Laplace transforms E[exp(-s * R)] vs exp(-c1^2 * (sqrt(1 + 2s/c1^2) - 1))
    print(f"  [Slot Traffic R_s] N=2^18, w={w}, c1={c1_eff:.4f} ({len(R_emp)} slots across {n_maps} random maps):")
    print(f"    Mean: emp={np.mean(R_emp):.5f} vs IG theory=1.00000")
    print(f"    Var:  emp={np.var(R_emp):.5f} vs IG theory={1.0/ig_shape:.5f} (with +2*theta finite correction: {(1+2*theta)/ig_shape:.5f})")
    print(f"    KS vs IG(1, c1^2): stat={ks.statistic:.4f}, p={ks.pvalue:.4f}")
    lt_slot = {}
    for s in [0.5, 1.0, 2.0, 5.0]:
        emp_lt = float(np.mean(np.exp(-s * R_emp)))
        th_lt = math.exp(-ig_shape * (math.sqrt(1.0 + 2.0 * s / ig_shape) - 1.0))
        print(f"    Laplace E[e^(-{s}*R)]: emp={emp_lt:.5f} vs IG theory={th_lt:.5f} (diff={emp_lt - th_lt:+.5f})")
        lt_slot[str(s)] = {"emp": emp_lt, "theory": th_lt}

    # 3B: Measure T_side = |T(d*)| - |T(u*)| - |T(v*)| for planted collision on true random maps!
    # Use smaller theta = 0.02 (N = 2^17, d = 2621) across 40 random maps x 100 planted/random collision pairs
    N2 = 2**17
    d2 = int(round(0.02 * N2))
    th2 = d2 / N2
    tside_vals = []
    for _ in range(30):
        f = rng.integers(0, N2, size=N2, dtype=np.int32)
        # Compute DP dest and exact basin size for each DP
        dest = np.full(N2, -2, dtype=np.int32)
        for x0 in range(N2):
            if dest[x0] != -2:
                continue
            path = []
            seen = {}
            x = x0
            while True:
                if dest[x] != -2:
                    d_hit = dest[x]
                    break
                if x in seen:
                    d_hit = -1
                    break
                seen[x] = len(path)
                path.append(x)
                nx = int(f[x])
                if nx < d2:
                    d_hit = nx
                    break
                x = nx
            for v in path:
                dest[v] = d_hit
        # For 200 random vertices y (standing in for y* = f(u*) = f(v*)), compute size of T(d*) minus ancestor tree of y!
        # Wait: T_side for y* is literally |T(d*)| - |T(u*)| - |T(v*)| = |T(d*)| - (subtree of y* excluding side-branches of y*)
        # Actually even cleaner: pick a random y, compute total basin |T(dest[y])| minus |T_anc(y)| (all ancestors of y before DP),
        # wait: |T_anc(y)| includes y's OTHER preimages too, so |T(dest[y])| - |T_anc(y)| is T_side along z_1..z_R (missing only z_0's ~1/theta branch, negligible as theta->0!).
        # Build reverse adjacency for exact ancestor size of y!
        rev = [[] for _ in range(N2)]
        for i in range(N2):
            if i >= d2:  # non-DP edges propagate upward
                rev[int(f[i])].append(i)
        dp_counts = np.bincount(dest[dest >= 0], minlength=d2)
        ys = rng.integers(d2, N2, size=100)
        for y in ys:
            y = int(y)
            dh = int(dest[y])
            if dh < 0:
                continue
            # Ancestor count of y (non-DP)
            st = [y]
            vis = {y}
            while st:
                c = st.pop()
                for p in rev[c]:
                    if p not in vis:
                        vis.add(p)
                        st.append(p)
            tside = max(0, int(dp_counts[dh]) - len(vis))
            tside_vals.append((th2 ** 2) * tside)
    C_emp = np.array(tside_vals)
    print(f"\n  [Downstream Masking Tree C = theta^2 * T_side] N=2^17, theta={th2:.4f} ({len(C_emp)} samples):")
    print(f"    Mean: emp={np.mean(C_emp):.4f} vs chi2(1) theory=1.0000")
    lt_c = {}
    for s in [0.5, 1.0, 2.0, 5.0]:
        emp_lt = float(np.mean(np.exp(-s * C_emp)))
        th_lt = 1.0 / math.sqrt(1.0 + 2.0 * s)
        print(f"    Laplace E[e^(-{s}*C)]: emp={emp_lt:.5f} vs (1+2s)^(-1/2)={th_lt:.5f} (diff={emp_lt - th_lt:+.5f})")
        lt_c[str(s)] = {"emp": emp_lt, "theory": th_lt}

    # 3C: Fresh-map 1-walk-per-map check of non-DP trapping p_trap(N, d) at c=0.25, 1.0, 2.0, 4.0!
    print(f"\n  [Fresh-Map Independent Single-Walk Check of p_trap(N=2^16, d)] (4000 fresh maps each):")
    N3 = 2**16
    trap_fresh = []
    for c in [0.25, 0.5, 1.0, 2.0, 4.0]:
        d3 = int(round(c * math.sqrt(N3)))
        traps = 0
        n_w = 4000
        for _ in range(n_w):
            # Exact deferred decisions walk (identical in law to uniform random map!)
            f_lazy = {}
            x = int(rng.integers(0, N3))
            seen = {x}
            while True:
                nx = f_lazy.get(x)
                if nx is None:
                    nx = int(rng.integers(0, N3))
                    f_lazy[x] = nx
                x = nx
                if x < d3:
                    break
                if x in seen:
                    traps += 1
                    break
                seen.add(x)
        p_emp = traps / n_w
        se = math.sqrt(p_emp * (1 - p_emp) / n_w)
        # Exact theory
        p_cont = 1.0 - c * math.sqrt(math.pi / 2.0) * erfcx(c / math.sqrt(2.0))
        z = (p_emp - p_cont) / se
        print(f"    c={c:4.2f}: emp={p_emp:.5f} +/- {se:.5f} | theory={p_cont:.5f} | z={z:+.2f}")
        trap_fresh.append({"c": c, "emp": p_emp, "se": se, "theory": p_cont, "z": z})

    return {"basin_theta": th_eff, "basin_n": int(len(all_basins)),
            "basin_e2_emp": basin_e2_emp, "basin_e2_se": basin_e2_se,
            "basin_e2_theory": basin_e2_theory,
            "slot_mean": float(np.mean(R_emp)), "slot_var": float(np.var(R_emp)),
            "slot_ig_var_theory": 1.0 / ig_shape, "slot_ks": float(ks.statistic),
            "slot_ks_p": float(ks.pvalue),
            "lt_slot": lt_slot, "lt_tside": lt_c, "trap_fresh": trap_fresh}


# ==============================================================================
# PART 4: EXACT CONTINUUM THEORY vs ALL EMPIRICAL PROBE RESULTS
# ==============================================================================
def exact_fubini_ow_kf(c1, beta, mean_field=False):
    """Exact 1-D adaptive quadrature (scipy.integrate.quad) for OW/KF total collisions
    and locate work via Fubini's theorem:
      E[totColKernel(beta, R + (A+B+C)/c1^2)]
        = int_0^beta (beta - s) * E[exp(-s*R)] * (1 + 2*s/c1^2)^(-3/2) ds,
      E[sqrt(pi/2)*(sqrt(A)+sqrt(B))*totColKernel(beta, R + (A+B+C)/c1^2)]
        = int_0^beta (beta - s) * E[exp(-s*R)] * 2*(1 + 2*s/c1^2)^(-2) ds,
    where E[exp(-s*R)] = exp(-c1^2*(sqrt(1 + 2*s/c1^2) - 1)) for R ~ IG(1, c1^2)
    and E[exp(-s*R)] = exp(-s) for naive mean-field R === 1.
    """
    c1_sq = c1 * c1

    def lap_r(s):
        if mean_field:
            return math.exp(-s)
        return math.exp(-c1_sq * (math.sqrt(1.0 + 2.0 * s / c1_sq) - 1.0))

    tot_int, _ = integrate.quad(
        lambda s: (beta - s) * lap_r(s) * ((1.0 + 2.0 * s / c1_sq) ** (-1.5)),
        0.0, beta, epsabs=1e-12, epsrel=1e-12, limit=200
    )
    loc_int, _ = integrate.quad(
        lambda s: (beta - s) * lap_r(s) * 2.0 * ((1.0 + 2.0 * s / c1_sq) ** (-2.0)),
        0.0, beta, epsabs=1e-12, epsrel=1e-12, limit=200
    )
    tot_w = tot_int / c1_sq
    loc_s = loc_int / (c1_sq * c1)
    col_s = beta / c1
    loc_frac = loc_s / (col_s + loc_s)
    return {"tot_w": float(tot_w), "col_s": float(col_s), "loc_s": float(loc_s), "locate_frac": float(loc_frac)}


def theory_vow_exact(mode, c1, beta, M=1000000, seed=202601, return_se=False):
    """Continuum evaluation for SFP (exact closed form) and OW/KF/FIFO (exact 1-D Fubini
    quadrature / closed form for tot_w & loc_s; 4-D Monte-Carlo sampling with M samples
    and fixed seed for dist_w, returning standard errors when return_se=True).
    """
    col_s = beta / c1
    if mode == "SFP":
        p1 = math.sqrt(1.0 + 2.0 / c1 ** 2) - 1.0
        pb = math.sqrt(1.0 + 2.0 * beta / c1 ** 2) - 1.0
        dist_w = 0.5 * c1 ** 2 * (2.0 * p1 * pb - p1 ** 2)
        tot_w = (beta - 0.5) / c1 ** 2
        loc_s = 2.0 * (beta - 0.5) / c1 ** 3
        ac = col_s / (2.0 * dist_w)
        at = (col_s + loc_s) / (2.0 * dist_w)
        vers = 1.0 / (2.0 * dist_w)
        loc_frac = loc_s / (col_s + loc_s)
        if return_se:
            return {
                "mode": mode, "c1": float(c1), "beta": float(beta), "method": "exact_closed_form",
                "M": 0, "seed": None,
                "tot_w": float(tot_w), "dist_w": float(dist_w), "se_dist_w": 0.0,
                "col_s": float(col_s), "loc_s": float(loc_s), "locate_frac": float(loc_frac),
                "vers_w_over_N": float(vers), "se_vers_w_over_N": 0.0,
                "alpha_col": float(ac), "se_alpha_col": 0.0,
                "alpha_tot": float(at), "se_alpha_tot": 0.0,
            }
        return tot_w, dist_w, col_s, loc_s, ac, at

    rng = np.random.default_rng(seed)
    A = rng.standard_normal(M) ** 2
    B = rng.standard_normal(M) ** 2
    la = A / (c1 ** 2)
    lb = B / (c1 ** 2)

    if mode in ("OW", "KF"):
        C = rng.standard_normal(M) ** 2
        R = invgauss.rvs(mu=1.0 / (c1 ** 2), scale=c1 ** 2, size=M, random_state=rng)
        lo = R + C / (c1 ** 2)
        Lam = la + lb + lo

        fub = exact_fubini_ow_kf(c1, beta, mean_field=False)
        tot_w = fub["tot_w"]
        loc_s = fub["loc_s"]

        if mode == "OW":
            # Vectorized 3-state CTMC in chunks of 40000
            phit = np.empty(M)
            bs = 40000
            for s0 in range(0, M, bs):
                s1 = min(M, s0 + bs)
                n = s1 - s0
                Q = np.zeros((n, 3, 3))
                Q[:, 0, 0] = -(la[s0:s1] + lb[s0:s1])
                Q[:, 0, 1] = lo[s0:s1]
                Q[:, 0, 2] = lo[s0:s1]
                Q[:, 1, 0] = la[s0:s1]
                Q[:, 1, 1] = -(lb[s0:s1] + lo[s0:s1])
                Q[:, 2, 0] = lb[s0:s1]
                Q[:, 2, 2] = -(la[s0:s1] + lo[s0:s1])
                w_e, V = np.linalg.eig(Q)
                Vinv = np.linalg.inv(V)
                c_vec = Vinv[:, :, 0]
                col_sums = np.sum(V, axis=1)
                surv = np.real(np.sum(col_sums * np.exp(w_e * beta) * c_vec, axis=1))
                phit[s0:s1] = 1.0 - surv
        else:
            def f_int(rate_other):
                diff = Lam - rate_other
                return (1.0 - np.exp(-Lam * beta)) - Lam * (np.exp(-rate_other * beta) - np.exp(-Lam * beta)) / np.where(np.abs(diff) > 1e-12, diff, 1e-12)
            phit = (la / Lam) * f_int(lb) + (lb / Lam) * f_int(la)

        samples = 0.5 * (c1 ** 2) * (phit / (A * B))
        method = "4D_continuum_MC_dist_plus_1D_Fubini_tot_loc"

    elif mode == "FIFO":
        # Exact zero-truncated Poisson + uniform sliding-window Monte-Carlo
        lam_a = la * beta
        lam_b = lb * beta
        p_nz_a = 1.0 - np.exp(-lam_a)
        p_nz_b = 1.0 - np.exp(-lam_b)
        p_11 = (2.0 * beta - 1.0) / (beta ** 2) if beta >= 1.0 else 1.0
        u_a = rng.uniform(np.exp(-lam_a), 1.0)
        k = np.maximum(poisson.ppf(u_a, lam_a).astype(int), 1)
        u_b = rng.uniform(np.exp(-lam_b), 1.0)
        m_cnt = np.maximum(poisson.ppf(u_b, lam_b).astype(int), 1)
        cond_hit = np.zeros(M)
        is_11 = (k == 1) & (m_cnt == 1)
        cond_hit[is_11] = p_11
        for idx in np.where(~is_11)[0]:
            ta = np.sort(rng.uniform(0.0, beta, size=k[idx]))
            tb = np.sort(rng.uniform(0.0, beta, size=m_cnt[idx]))
            ia = ib = 0
            hit = 0.0
            while ia < len(ta) and ib < len(tb):
                d = ta[ia] - tb[ib]
                if abs(d) <= 1.0:
                    hit = 1.0
                    break
                elif d < 0:
                    ia += 1
                else:
                    ib += 1
            cond_hit[idx] = hit
        phit = p_nz_a * p_nz_b * cond_hit
        samples = 0.5 * (c1 ** 2) * (phit / (A * B))
        tot_w = (beta - 0.5) / c1 ** 2
        loc_s = 2.0 * (beta - 0.5) / c1 ** 3
        method = "continuum_MC_dist_plus_closed_form_tot_loc"
    else:
        raise ValueError(f"Unknown mode: {mode}")

    dist_w = float(np.mean(samples))
    se_dist_w = float(np.std(samples, ddof=1) / math.sqrt(M))
    ac = col_s / (2.0 * dist_w)
    at = (col_s + loc_s) / (2.0 * dist_w)
    vers = 1.0 / (2.0 * dist_w)
    rel_se = se_dist_w / dist_w
    se_ac = ac * rel_se
    se_at = at * rel_se
    se_vers = vers * rel_se
    loc_frac = loc_s / (col_s + loc_s)
    if return_se:
        return {
            "mode": mode, "c1": float(c1), "beta": float(beta), "method": method,
            "M": int(M), "seed": int(seed),
            "tot_w": float(tot_w), "dist_w": float(dist_w), "se_dist_w": float(se_dist_w),
            "col_s": float(col_s), "loc_s": float(loc_s), "locate_frac": float(loc_frac),
            "vers_w_over_N": float(vers), "se_vers_w_over_N": float(se_vers),
            "alpha_col": float(ac), "se_alpha_col": float(se_ac),
            "alpha_tot": float(at), "se_alpha_tot": float(se_at),
        }
    return tot_w, dist_w, col_s, loc_s, ac, at


def cross_check_all():
    base = os.path.dirname(__file__)
    single_path = os.path.join(base, "vow_single_dp_results.json")
    golden_path = os.path.join(base, "vow_golden_results.json")
    eval_M = 1000000
    eval_seed = 202601
    eval_cache = {}

    def get_high_prec(mode, c1, beta):
        key = (mode, round(float(c1), 10), round(float(beta), 10))
        if key not in eval_cache:
            eval_cache[key] = theory_vow_exact(mode, c1, beta, M=eval_M, seed=eval_seed, return_se=True)
        return eval_cache[key]

    print("\n" + "=" * 115)
    print("PART 4A: PARALLEL SINGLE-COLLISION EXACT 1-D HAZARD QUADRATURE vs EMPIRICAL (vow_single_dp_results.json)")
    print("=" * 115)
    single_check = []
    if not os.path.exists(single_path):
        print(f"  [WARNING] Missing {single_path}; run scripts/vow_single_dp_probe.py first.")
    else:
        sdata = json.load(open(single_path))
        for row in sdata["single_collision"]:
            if row["table_w"] is not None or row["c3"] < 15.0 or row["c"] < 15.0:
                continue
            N, c, m = row["N"], row["c"], row["m"]
            th = c / math.sqrt(N)
            # Exact 1-D adaptive quadrature: E[T_wall] = int_0^inf exp(-Lambda(t)) dt
            def surv(t):
                Lam = (m ** 2 / N) * (0.5 * t ** 2 - t / th + (1.0 - math.exp(-th * t)) / (th ** 2))
                return math.exp(-min(Lam, 700.0))
            t_exact, _ = integrate.quad(surv, 0, np.inf, limit=200)
            t_cubic = sp_gamma(4.0 / 3.0) * ((6.0 * N / (th * m ** 2)) ** (1.0 / 3.0))
            emp = row["mean_wall"]
            se = row["se_wall"]
            vow = row["vow_pred"]
            print(f"  N=2^{int(math.log2(N)):2d} c={c:4.1f} m={m:2d} | emp={emp:6.1f}+/-{se:4.1f} | "
                  f"OUR_EXACT={t_exact:6.1f} (ratio={emp/t_exact:.4f}) | "
                  f"vOW={vow:6.1f} (ratio={emp/vow:.4f}) | cubic_asymp={t_cubic:6.1f}")
            single_check.append({
                "N": N, "c": c, "m": m, "emp": emp, "se": se,
                "our_exact_integral": t_exact, "vow_pred": vow, "cubic_asymp": t_cubic
            })

    print("\n" + "=" * 125)
    print(f"PART 4B: GOLDEN-COLLISION CONTINUUM THEORY (SFP closed-form; OW/KF/FIFO 4-D MC M={eval_M}, seed={eval_seed}) vs EMPIRICAL")
    print("=" * 125)
    golden_check = []
    golden_e2e_check = []
    if not os.path.exists(golden_path):
        print(f"  [WARNING] Missing {golden_path}; run scripts/vow_golden_probe.py first.")
    else:
        gdata = json.load(open(golden_path))
        for row in gdata["exp_a_single_version"]:
            if row["c3"] < 15.0:
                continue
            mode, c1, c2 = row["mode"], row["c1"], row["c2"]
            th = get_high_prec(mode, c1, c2)
            dist_th, se_d = th["dist_w"], th["se_dist_w"]
            ac_th, se_ac = th["alpha_col"], th["se_alpha_col"]
            at_th, se_at = th["alpha_tot"], th["se_alpha_tot"]
            print(f"  {mode:4s} N=2^{int(math.log2(row['N'])):2d} w={row['w']:3d} ({c1:4.2f},{c2:5.2f}) | "
                  f"dist/w: emp={row['dist_col_w']:.4f}+/-{row['se_dist_col_w']:.4f} vs th={dist_th:.4f}+/-{se_d:.4f} (rel={100*(row['dist_col_w']/dist_th-1):+5.2f}%) | "
                  f"a_col: emp={row['alpha_collect']:.4f} vs th={ac_th:.4f}+/-{se_ac:.4f} | "
                  f"a_tot: emp={row['alpha_total']:.4f} vs th={at_th:.4f}+/-{se_at:.4f}")
            golden_check.append({
                "mode": mode, "N": row["N"], "w": row["w"], "c1": c1, "c2": c2,
                "emp_dist_w": row["dist_col_w"], "se_dist_w": row["se_dist_col_w"],
                "th_dist_w": dist_th, "th_se_dist_w": se_d,
                "emp_tot_w": row["tot_col_w"], "th_tot_w": th["tot_w"],
                "emp_ac": row["alpha_collect"], "th_ac": ac_th, "th_se_ac": se_ac,
                "emp_at": row["alpha_total"], "th_at": at_th, "th_se_at": se_at,
            })
        print("\n  [End-to-End Multi-Version Exp B Cross-Check]")
        for row in gdata["exp_b_end_to_end"]:
            mode, c1, c2, c3 = row["mode"], row["c1"], row["c2"], row["c3"]
            th = get_high_prec(mode, c1, c2)
            print(f"  E2E {mode:4s} ({c1:4.2f},{c2:5.2f},c3={c3:4.1f},n={row['n_runs']}) | "
                  f"v*w/N: emp={row['versions_w_over_N']:.4f} vs th={th['vers_w_over_N']:.4f}+/-{th['se_vers_w_over_N']:.4f} | "
                  f"a_col: emp={row['alpha_collect']:.4f}+/-{row['se_alpha_collect']:.4f} vs th={th['alpha_col']:.4f}+/-{th['se_alpha_col']:.4f} | "
                  f"a_tot: emp={row['alpha_total']:.4f}+/-{row['se_alpha_total']:.4f} vs th={th['alpha_tot']:.4f}+/-{th['se_alpha_tot']:.4f}")
            golden_e2e_check.append({
                "mode": mode, "N": row["N"], "w": row["w"], "c1": c1, "c2": c2, "c3": c3, "n_runs": row["n_runs"],
                "emp_vers_w_over_N": row["versions_w_over_N"],
                "th_vers_w_over_N": th["vers_w_over_N"], "th_se_vers_w_over_N": th["se_vers_w_over_N"],
                "emp_ac": row["alpha_collect"], "se_emp_ac": row["se_alpha_collect"],
                "th_ac": th["alpha_col"], "th_se_ac": th["se_alpha_col"],
                "emp_at": row["alpha_total"], "se_emp_at": row["se_alpha_total"],
                "th_at": th["alpha_tot"], "th_se_at": th["se_alpha_tot"],
            })

    # Part 4C: Exact 1-D Mean-Field vs IG Reference + Two-Stage Optimization Across All 4 Disciplines
    print("\n" + "=" * 120)
    print(f"PART 4C: REFERENCE COMPARISON & TWO-STAGE CONTINUUM OPTIMA (Stage 1 CRN Grid -> Stage 2 Unbiased MC M={eval_M}, seed={eval_seed})")
    print("=" * 120)

    # Exact 1-D Fubini Mean-Field (R===1) vs IG(1, c1^2) at vOW 1999 ref (2.25, 10.0)
    mf_ref = exact_fubini_ow_kf(2.25, 10.0, mean_field=True)
    ow_ref = get_high_prec("OW", 2.25, 10.0)
    print(f"  [Mean-Field vs IG at (2.25, 10.0), exact 1-D Fubini quad]")
    print(f"    Naive Mean-Field (R=1): tot/w = {mf_ref['tot_w']:.6f} ({100*(mf_ref['tot_w']/ow_ref['tot_w']-1):+.2f}% vs IG)")
    print(f"    IG(1, c1^2) Continuum:  tot/w = {ow_ref['tot_w']:.6f} (exact 1-D), locate_frac = {100*ow_ref['locate_frac']:.2f}% (exact 1-D)")
    print(f"    4-D MC (M={eval_M}, seed={eval_seed}): dist/w = {ow_ref['dist_w']:.4f}+/-{ow_ref['se_dist_w']:.4f}, "
          f"vers*w/N = {ow_ref['vers_w_over_N']:.4f}+/-{ow_ref['se_vers_w_over_N']:.4f}, "
          f"a_col = {ow_ref['alpha_col']:.4f}+/-{ow_ref['se_alpha_col']:.4f}, a_tot = {ow_ref['alpha_tot']:.4f}+/-{ow_ref['se_alpha_tot']:.4f}")

    # Stage 1: Common Random Numbers (CRN) grid search across OW, KF, FIFO
    best_ow_c_g = (1e9, None, None)
    for c1 in [1.45, 1.50, 1.55, 1.60, 1.65, 1.70, 1.75]:
        for b in [6.5, 7.0, 7.5, 8.0, 8.5, 9.0, 9.5]:
            r = theory_vow_exact("OW", c1, b, M=120000, seed=101, return_se=True)
            if r["alpha_col"] < best_ow_c_g[0]:
                best_ow_c_g = (r["alpha_col"], c1, b)

    best_ow_t_g = (1e9, None, None)
    for c1 in [2.15, 2.20, 2.25, 2.30, 2.35]:
        for b in [9.0, 9.5, 10.0, 10.5, 11.0, 11.5]:
            r = theory_vow_exact("OW", c1, b, M=120000, seed=101, return_se=True)
            if r["alpha_tot"] < best_ow_t_g[0]:
                best_ow_t_g = (r["alpha_tot"], c1, b)

    best_kf_c_g = (1e9, None, None)
    for c1 in [1.40, 1.45, 1.50, 1.55, 1.60, 1.65, 1.70]:
        for b in [3.0, 3.5, 4.0, 4.5, 5.0, 5.5]:
            r = theory_vow_exact("KF", c1, b, M=250000, seed=103, return_se=True)
            if r["alpha_col"] < best_kf_c_g[0]:
                best_kf_c_g = (r["alpha_col"], c1, b)

    best_kf_t_g = (1e9, None, None)
    for c1 in [2.00, 2.05, 2.10, 2.15, 2.20, 2.25, 2.30]:
        for b in [3.5, 4.0, 4.5, 5.0, 5.5, 6.0]:
            r = theory_vow_exact("KF", c1, b, M=250000, seed=103, return_se=True)
            if r["alpha_tot"] < best_kf_t_g[0]:
                best_kf_t_g = (r["alpha_tot"], c1, b)

    best_fifo_c_g = (1e9, None, None)
    for c1 in [1.05, 1.10, 1.15, 1.20, 1.25]:
        for b in [3.0, 3.5, 4.0, 4.5, 5.0]:
            r = theory_vow_exact("FIFO", c1, b, M=100000, seed=102, return_se=True)
            if r["alpha_col"] < best_fifo_c_g[0]:
                best_fifo_c_g = (r["alpha_col"], c1, b)

    best_fifo_t_g = (1e9, None, None)
    for c1 in [2.35, 2.40, 2.45, 2.50, 2.55]:
        for b in [5.5, 6.0, 6.5, 7.0, 7.5, 8.0]:
            r = theory_vow_exact("FIFO", c1, b, M=100000, seed=102, return_se=True)
            if r["alpha_tot"] < best_fifo_t_g[0]:
                best_fifo_t_g = (r["alpha_tot"], c1, b)

    # Stage 2: Independent unbiased high-precision evaluation (M=1,000,000, seed=202601)
    ow_c = get_high_prec("OW", best_ow_c_g[1], best_ow_c_g[2])
    ow_t = get_high_prec("OW", best_ow_t_g[1], best_ow_t_g[2])
    kf_c = get_high_prec("KF", best_kf_c_g[1], best_kf_c_g[2])
    kf_t = get_high_prec("KF", best_kf_t_g[1], best_kf_t_g[2])
    fifo_c = get_high_prec("FIFO", best_fifo_c_g[1], best_fifo_c_g[2])
    fifo_t = get_high_prec("FIFO", best_fifo_t_g[1], best_fifo_t_g[2])
    sfp_b1 = get_high_prec("SFP", math.sqrt(2.0 / 3.0), 1.0)
    sfp_c = get_high_prec("SFP", 1.0683822249297696, 2.2055693933137395)
    sfp_t = get_high_prec("SFP", 2.244058049896684, 2.82618798976952)

    def _gain(val, ref_val):
        return 100.0 * (1.0 - val / ref_val)

    print(f"  OW   (vOW 1999 ref 2.25, 10.0):  a_col = {ow_ref['alpha_col']:.4f}+/-{ow_ref['se_alpha_col']:.4f}, a_tot = {ow_ref['alpha_tot']:.4f}+/-{ow_ref['se_alpha_tot']:.4f}")
    print(f"  OW   (Best Collect / H&G):       a_col = {ow_c['alpha_col']:.4f}+/-{ow_c['se_alpha_col']:.4f} ({_gain(ow_c['alpha_col'], ow_ref['alpha_col']):+.2f}%) at ({ow_c['c1']:.2f}, {ow_c['beta']:.1f})")
    print(f"  OW   (Best Total / Full BT):     a_tot = {ow_t['alpha_tot']:.4f}+/-{ow_t['se_alpha_tot']:.4f} ({_gain(ow_t['alpha_tot'], ow_ref['alpha_tot']):+.2f}%) at ({ow_t['c1']:.2f}, {ow_t['beta']:.1f})")
    print(f"  KF   (Best Collect / H&G):       a_col = {kf_c['alpha_col']:.4f}+/-{kf_c['se_alpha_col']:.4f} ({_gain(kf_c['alpha_col'], ow_ref['alpha_col']):+.2f}%) at ({kf_c['c1']:.2f}, {kf_c['beta']:.1f})")
    print(f"  KF   (Best Total / Full BT):     a_tot = {kf_t['alpha_tot']:.4f}+/-{kf_t['se_alpha_tot']:.4f} ({_gain(kf_t['alpha_tot'], ow_ref['alpha_tot']):+.2f}%) at ({kf_t['c1']:.2f}, {kf_t['beta']:.1f})")
    print(f"  SFP  (Pure Fill-w, beta=1):      a_col = {sfp_b1['alpha_col']:.4f} (exact, {_gain(sfp_b1['alpha_col'], ow_ref['alpha_col']):+.2f}%), a_tot = {sfp_b1['alpha_tot']:.4f} (exact, {_gain(sfp_b1['alpha_tot'], ow_ref['alpha_tot']):+.2f}%)")
    print(f"  SFP  (Exact Opt Collect / H&G):  a_col = {sfp_c['alpha_col']:.4f} (exact, {_gain(sfp_c['alpha_col'], ow_ref['alpha_col']):+.2f}%) at ({sfp_c['c1']:.4f}, {sfp_c['beta']:.4f})")
    print(f"  SFP  (Exact Opt Total / Full BT):a_tot = {sfp_t['alpha_tot']:.4f} (exact, {_gain(sfp_t['alpha_tot'], ow_ref['alpha_tot']):+.2f}%) at ({sfp_t['c1']:.4f}, {sfp_t['beta']:.4f})")
    print(f"  FIFO (Best Collect / H&G):       a_col = {fifo_c['alpha_col']:.4f}+/-{fifo_c['se_alpha_col']:.4f} ({_gain(fifo_c['alpha_col'], ow_ref['alpha_col']):+.2f}%) at ({fifo_c['c1']:.2f}, {fifo_c['beta']:.1f})")
    print(f"  FIFO (Best Total / Full BT):     a_tot = {fifo_t['alpha_tot']:.4f}+/-{fifo_t['se_alpha_tot']:.4f} ({_gain(fifo_t['alpha_tot'], ow_ref['alpha_tot']):+.2f}%) at ({fifo_t['c1']:.2f}, {fifo_t['beta']:.1f})")

    # Part 4D: Crumb-Parameterized alpha(kappa) Comparison at kappa = 0.15
    print("\n" + "=" * 120)
    print(f"PART 4D: HANSEL & GRETEL RESIDUAL LOCATE COST COMPARISON AT kappa = 0.15 (Unbiased MC M={eval_M}, seed={eval_seed})")
    print("=" * 120)
    kappa = 0.15

    def _alpha_k(rec, k):
        val = (rec["col_s"] + k * rec["loc_s"]) / (2.0 * rec["dist_w"])
        se = val * (rec["se_dist_w"] / rec["dist_w"]) if rec["se_dist_w"] > 0 else 0.0
        return float(val), float(se)

    best_ow_k15_g = (1e9, None, None)
    for c1 in [1.65, 1.70, 1.75, 1.80, 1.85, 1.90]:
        for b in [7.5, 8.0, 8.5, 9.0, 9.5]:
            r = theory_vow_exact("OW", c1, b, M=120000, seed=104, return_se=True)
            ak, _ = _alpha_k(r, kappa)
            if ak < best_ow_k15_g[0]:
                best_ow_k15_g = (ak, c1, b)

    ow_18_85 = get_high_prec("OW", 1.8, 8.5)
    ow_k15_opt = get_high_prec("OW", best_ow_k15_g[1], best_ow_k15_g[2])
    sfp_125_23 = get_high_prec("SFP", 1.25, 2.3)
    sfp_k15_opt = get_high_prec("SFP", 1.432528, 2.381373)

    ow_18_val, ow_18_se = _alpha_k(ow_18_85, kappa)
    ow_opt_val, ow_opt_se = _alpha_k(ow_k15_opt, kappa)
    sfp_125_val, _ = _alpha_k(sfp_125_23, kappa)
    sfp_opt_val, _ = _alpha_k(sfp_k15_opt, kappa)
    gain_fixed = _gain(sfp_125_val, ow_18_val)
    gain_opt = _gain(sfp_opt_val, ow_opt_val)

    print(f"  OW (1.80, 8.5)    a(0.15) = {ow_18_val:.4f}+/-{ow_18_se:.4f}")
    print(f"  SFP (1.25, 2.3)   a(0.15) = {sfp_125_val:.4f} (exact closed form)  =>  gain = {gain_fixed:+.2f}%")
    print(f"  OW opt ({ow_k15_opt['c1']:.2f},{ow_k15_opt['beta']:.1f}) a(0.15) = {ow_opt_val:.4f}+/-{ow_opt_se:.4f}")
    print(f"  SFP opt (1.43,2.38) a(0.15) = {sfp_opt_val:.4f} (exact closed form)  =>  gain = {gain_opt:+.2f}%")

    optima = {
        "eval_M": eval_M,
        "eval_seed": eval_seed,
        "mean_field_ref_225_10": mf_ref,
        "ow_ref_225_10": ow_ref,
        "ow_best_collect": ow_c,
        "ow_best_total": ow_t,
        "kf_best_collect": kf_c,
        "kf_best_total": kf_t,
        "sfp_beta1": sfp_b1,
        "sfp_best_collect": sfp_c,
        "sfp_best_total": sfp_t,
        "fifo_best_collect": fifo_c,
        "fifo_best_total": fifo_t,
        "kappa_015": {
            "kappa": kappa,
            "ow_18_85": {"alpha_k15": ow_18_val, "se": ow_18_se, "c1": 1.8, "beta": 8.5},
            "sfp_125_23": {"alpha_k15": sfp_125_val, "se": 0.0, "c1": 1.25, "beta": 2.3},
            "gain_fixed_pct": float(gain_fixed),
            "ow_opt": {"alpha_k15": ow_opt_val, "se": ow_opt_se, "c1": ow_k15_opt["c1"], "beta": ow_k15_opt["beta"]},
            "sfp_opt": {"alpha_k15": sfp_opt_val, "se": 0.0, "c1": sfp_k15_opt["c1"], "beta": sfp_k15_opt["beta"]},
            "gain_opt_pct": float(gain_opt),
        },
    }
    return single_check, golden_check, golden_e2e_check, optima


if __name__ == "__main__":
    t0 = time.time()
    c1 = verify_exact_finite_N_identities()
    c2 = verify_symbolic_theorems()
    c3 = verify_microscopic_laws()
    sc, gc, ge2e, opt = cross_check_all()
    out_path = os.path.join(os.path.dirname(__file__), "vow_theory_check_results.json")
    with open(out_path, "w") as fp:
        json.dump({
            "part1_exact_finite_N": c1,
            "part2_symbolic": c2,
            "part3_microscopic": c3,
            "part4a_single_check": sc,
            "part4b_golden_check": gc,
            "part4b_golden_e2e_check": ge2e,
            "part4c_optima": opt,
            "elapsed_sec": time.time() - t0,
        }, fp, indent=2)
    print(f"\nSaved theory check results to {out_path} in {time.time() - t0:.1f}s")
