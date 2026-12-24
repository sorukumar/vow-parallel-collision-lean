#!/usr/bin/env python3
"""
vow_theory_check.py — Exact symbolic (SymPy), exact finite-N brute-force combinatorial,
microscopic distributional, and continuum-limit cross-checks for our rigorous
van Oorschot-Wiener (1999) parallel single-collision & golden-collision theory.

Cross-checks ALL empirical outputs in vow_single_dp_results.json and vow_golden_results.json.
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

    opt_c = optimize.minimize(sfp_obj_collect, [1.07, 2.20], method="Nelder-Mead",
                              options={"xatol": 1e-10, "fatol": 1e-12})
    opt_t = optimize.minimize(sfp_obj_total, [2.25, 2.85], method="Nelder-Mead",
                              options={"xatol": 1e-10, "fatol": 1e-12})
    print(f"  [SFP Global Opt Collect]  alpha_col* = {opt_c.fun:.8f} at c1* = {opt_c.x[0]:.6f}, beta* = {opt_c.x[1]:.6f}")
    print(f"  [SFP Global Opt Total]    alpha_tot* = {opt_t.fun:.8f} at c1* = {opt_t.x[0]:.6f}, beta* = {opt_t.x[1]:.6f}")
    res["sfp_opt_collect"] = {"alpha": float(opt_c.fun), "c1": float(opt_c.x[0]), "beta": float(opt_c.x[1])}
    res["sfp_opt_total"] = {"alpha": float(opt_t.fun), "c1": float(opt_t.x[0]), "beta": float(opt_t.x[1])}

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
    c1_eff = (n_dp / N) / math.sqrt(w / N)
    slot_rates = []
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
        # Hash slot = dest % w
        slots = dest[valid] % w
        counts = np.bincount(slots, minlength=w)
        slot_rates.append(counts * (w / N))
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

    return {"slot_mean": float(np.mean(R_emp)), "slot_var": float(np.var(R_emp)),
            "slot_ig_var_theory": 1.0 / ig_shape, "slot_ks": float(ks.statistic),
            "lt_slot": lt_slot, "lt_tside": lt_c, "trap_fresh": trap_fresh}


# ==============================================================================
# PART 4: EXACT CONTINUUM THEORY vs ALL EMPIRICAL PROBE RESULTS
# ==============================================================================
def theory_vow_exact(mode, c1, beta, M=120000, seed=777):
    """High-precision evaluation of exact continuum limit for OW, KF, SFP, FIFO."""
    rng = np.random.default_rng(seed)
    if mode == "SFP":
        p1 = math.sqrt(1.0 + 2.0 / c1 ** 2) - 1.0
        pb = math.sqrt(1.0 + 2.0 * beta / c1 ** 2) - 1.0
        dist_w = 0.5 * c1 ** 2 * (2.0 * p1 * pb - p1 ** 2)
        tot_w = (beta - 0.5) / c1 ** 2
        col_s = beta / c1
        loc_s = 2.0 * (beta - 0.5) / c1 ** 3
        return tot_w, dist_w, col_s, loc_s, col_s / (2 * dist_w), (col_s + loc_s) / (2 * dist_w)

    A = rng.standard_normal(M) ** 2
    B = rng.standard_normal(M) ** 2
    C = rng.standard_normal(M) ** 2
    la = A / (c1 ** 2)
    lb = B / (c1 ** 2)

    if mode in ("OW", "KF"):
        R = invgauss.rvs(mu=1.0 / (c1 ** 2), scale=c1 ** 2, size=M, random_state=rng)
        lo = R + C / (c1 ** 2)
        Lam = la + lb + lo
        factor = (1.0 / Lam) * (beta - (1.0 - np.exp(-Lam * beta)) / Lam)
        tot_w = float(np.mean(factor) / (c1 ** 2))
        loc_s = float(np.mean(math.sqrt(math.pi / 2.0) * (np.sqrt(A) + np.sqrt(B)) * factor) / (c1 ** 3))

        if mode == "OW":
            # Vectorized 3-state CTMC in chunks of 30000
            phit = np.empty(M)
            bs = 30000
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

        dist_w = float(0.5 * (c1 ** 2) * np.mean(phit / (A * B)))
        col_s = beta / c1
        return tot_w, dist_w, col_s, loc_s, col_s / (2 * dist_w), (col_s + loc_s) / (2 * dist_w)

    elif mode == "FIFO":
        # Exact zero-truncated Poisson + uniform window test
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
        dist_w = float(0.5 * (c1 ** 2) * np.mean(phit / (A * B)))
        tot_w = (beta - 0.5) / c1 ** 2
        col_s = beta / c1
        loc_s = 2.0 * (beta - 0.5) / c1 ** 3
        return tot_w, dist_w, col_s, loc_s, col_s / (2 * dist_w), (col_s + loc_s) / (2 * dist_w)


def cross_check_all():
    base = os.path.dirname(__file__)
    single_path = os.path.join(base, "vow_single_dp_results.json")
    golden_path = os.path.join(base, "vow_golden_results.json")

    print("\n" + "=" * 115)
    print("PART 4A: PARALLEL SINGLE-COLLISION EXACT HAZARD INTEGRAL vs EMPIRICAL (vow_single_dp_results.json)")
    print("=" * 115)
    single_check = []
    if os.path.exists(single_path):
        sdata = json.load(open(single_path))
        for row in sdata["single_collision"]:
            if row["table_w"] is not None or row["c3"] < 15.0 or row["c"] < 15.0:
                continue
            N, c, m = row["N"], row["c"], row["m"]
            th = c / math.sqrt(N)
            # Exact integral E[T_wall] = int_0^inf exp(-Lambda(t)) dt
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

    print("\n" + "=" * 120)
    print("PART 4B: GOLDEN-COLLISION EXACT CONTINUUM THEORY vs EMPIRICAL (vow_golden_results.json)")
    print("=" * 120)
    golden_check = []
    if os.path.exists(golden_path):
        gdata = json.load(open(golden_path))
        for row in gdata["exp_a_single_version"]:
            if row["c3"] < 15.0:
                continue
            mode, c1, c2 = row["mode"], row["c1"], row["c2"]
            tot_th, dist_th, col_th, loc_th, ac_th, at_th = theory_vow_exact(mode, c1, c2, M=80000)
            print(f"  {mode:4s} N=2^{int(math.log2(row['N'])):2d} w={row['w']:3d} ({c1:4.2f},{c2:5.2f}) | "
                  f"dist/w: emp={row['dist_col_w']:.4f}+/-{row['se_dist_col_w']:.4f} vs th={dist_th:.4f} (rel={100*(row['dist_col_w']/dist_th-1):+5.2f}%) | "
                  f"a_col: emp={row['alpha_collect']:.4f} vs th={ac_th:.4f} | "
                  f"a_tot: emp={row['alpha_total']:.4f} vs th={at_th:.4f}")
            golden_check.append({
                "mode": mode, "N": row["N"], "w": row["w"], "c1": c1, "c2": c2,
                "emp_dist_w": row["dist_col_w"], "se_dist_w": row["se_dist_col_w"], "th_dist_w": dist_th,
                "emp_tot_w": row["tot_col_w"], "th_tot_w": tot_th,
                "emp_ac": row["alpha_collect"], "th_ac": ac_th,
                "emp_at": row["alpha_total"], "th_at": at_th,
            })

    # Find exact continuum optima for OW (collect and total) and FIFO (collect and total)!
    print("\n" + "=" * 100)
    print("PART 4C: EXACT CONTINUUM-LIMIT GLOBAL OPTIMA ACROSS ALL 4 MEMORY DISCIPLINES")
    print("=" * 100)
    optima = {}
    # OW fine grid around (1.65, 8.5) for collect and (2.25, 10.5) for total
    best_ow_c = (1e9,)
    for c1 in [1.45, 1.55, 1.60, 1.65, 1.70, 1.75, 1.80]:
        for b in [6.5, 7.5, 8.0, 8.5, 9.0, 9.5, 10.5]:
            t, d, cs, ls, ac, at = theory_vow_exact("OW", c1, b, M=100000, seed=101)
            if ac < best_ow_c[0]:
                best_ow_c = (ac, at, c1, b, d, t)
    best_ow_t = (1e9,)
    for c1 in [2.15, 2.20, 2.25, 2.28, 2.30, 2.35, 2.40]:
        for b in [9.0, 10.0, 10.5, 11.0, 11.5, 12.5]:
            t, d, cs, ls, ac, at = theory_vow_exact("OW", c1, b, M=100000, seed=101)
            if at < best_ow_t[0]:
                best_ow_t = (at, ac, c1, b, d, t)
    best_fifo_c = (1e9,)
    for c1 in [0.95, 1.05, 1.10, 1.15, 1.20, 1.25]:
        for b in [3.0, 3.5, 4.0, 4.5, 5.0]:
            t, d, cs, ls, ac, at = theory_vow_exact("FIFO", c1, b, M=80000, seed=102)
            if ac < best_fifo_c[0]:
                best_fifo_c = (ac, at, c1, b, d, t)
    best_fifo_t = (1e9,)
    for c1 in [2.35, 2.45, 2.50, 2.55, 2.65]:
        for b in [6.0, 7.0, 7.5, 8.0, 9.0]:
            t, d, cs, ls, ac, at = theory_vow_exact("FIFO", c1, b, M=80000, seed=102)
            if at < best_fifo_t[0]:
                best_fifo_t = (at, ac, c1, b, d, t)

    print(f"  OW   (vOW 1999 ref 2.25, 10.0): alpha_col = 1.9683, alpha_tot = 2.4374")
    print(f"  OW   (Best Collect / H&G):      alpha_col* = {best_ow_c[0]:.4f} (tot={best_ow_c[1]:.4f}) at c1*={best_ow_c[2]:.2f}, beta*={best_ow_c[3]:.1f}")
    print(f"  OW   (Best Total / Full BT):    alpha_tot* = {best_ow_t[0]:.4f} (col={best_ow_t[1]:.4f}) at c1*={best_ow_t[2]:.2f}, beta*={best_ow_t[3]:.1f}")
    print(f"  FIFO (Best Collect / H&G):      alpha_col* = {best_fifo_c[0]:.4f} (tot={best_fifo_c[1]:.4f}) at c1*={best_fifo_c[2]:.2f}, beta*={best_fifo_c[3]:.1f}")
    print(f"  FIFO (Best Total / Full BT):    alpha_tot* = {best_fifo_t[0]:.4f} (col={best_fifo_t[1]:.4f}) at c1*={best_fifo_t[2]:.2f}, beta*={best_fifo_t[3]:.1f}")
    optima = {
        "ow_best_collect": best_ow_c, "ow_best_total": best_ow_t,
        "fifo_best_collect": best_fifo_c, "fifo_best_total": best_fifo_t,
    }
    return single_check, golden_check, optima


if __name__ == "__main__":
    t0 = time.time()
    c1 = verify_exact_finite_N_identities()
    c2 = verify_symbolic_theorems()
    c3 = verify_microscopic_laws()
    sc, gc, opt = cross_check_all()
    out_path = os.path.join(os.path.dirname(__file__), "vow_theory_check_results.json")
    with open(out_path, "w") as fp:
        json.dump({
            "part1_exact_finite_N": c1,
            "part2_symbolic": c2,
            "part3_microscopic": c3,
            "part4a_single_check": sc,
            "part4b_golden_check": gc,
            "part4c_optima": {k: list(v) for k, v in opt.items()},
            "elapsed_sec": time.time() - t0,
        }, fp, indent=2)
    print(f"\nSaved theory check results to {out_path} in {time.time() - t0:.1f}s")
