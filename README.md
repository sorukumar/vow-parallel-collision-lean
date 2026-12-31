# Rigorous Theory of van Oorschot–Wiener Parallel Collision and Golden-Collision Search

- **Archival records:** Zenodo DOI [`10.5281/zenodo.25845213`](https://doi.org/10.5281/zenodo.25845213) (concept [`10.5281/zenodo.25695856`](https://doi.org/10.5281/zenodo.25695856)) · Hexagon [`hexagon:2612.09564v2`](https://hexagonmath.org/2612.09564v2)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving nine theorems across four milestones (`M1`–`M4`) on **parallel distinguished-point (DP) single-collision and golden-collision search in the uniform random-function model (`f : Fin N → Fin N`)**, paired with exact continuum, branching, and continuous-time Markov chain (CTMC) analyses of van Oorschot and Wiener (*Journal of Cryptology*, 1999) §§3–4.

This repository addresses long-standing heuristic gaps in classical parallel collision cryptanalysis—including van Oorschot–Wiener (1999), Schulte-Geers (2000), Galbraith (2012, Ch. 14), and Beame–Clifford–Machmouchi (FOCS 2013)—informing rigorous classical time–memory security accounting for generic claw-finding, meet-in-the-middle (MITM), isogeny path-finding (`vOW4SIKE` / Delfs–Galbraith / CSIDH), double encryption, and parallel ECDLP. All nine frozen theorems in [`Challenge.lean`](Challenge.lean) are proved unconditionally from Mathlib with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## Core Contributions & Positioning

For 27 years, the standard cost formulas of parallel distinguished-point collision search—both the single-collision runtime $\frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$ and the golden-collision empirical constants ($c_1 = 2.25$, $c_2 = 10$, $c_3 = 20$, $1.3 w$ total / $1.1 w$ distinct collisions, $0.45 N/w$ versions, $20\%$ locate work, and work constant $\approx 2.5$)—have rested on heuristic arguments and simulation fits, with Beame, Clifford, and Machmouchi (FOCS 2013, p. 6) observing of vOW's golden-collision bound that *"it is unclear whether this can ever be made rigorous."*

Our development resolves these gaps along five axes, keeping a strict boundary between **machine-checked Lean 4 theorems** and **numerical/Monte-Carlo companion verification (`scripts/`)**:

1. **Exact Finite-$N$ DP Ancestor-Tree Laws & Symmetry (M1, Theorems 1–2):** Proves exact finite-$N$ Cayley–Abel single and joint golden-pair ancestor-tree distributions on uniform `f : Fin N → Fin N` (including the load-bearing `y ∈ D` condition for `nonDPAnc` and the unconditional `branchAnc` law on `Fcol`), and turns vOW 1999's heuristic $\frac{2}{N}\mathbb{E}[\text{distinct collisions}]$ into an exact finite-$N$ $S_N$-equivariant identity with $\frac{2}{N-1}$.
2. **Exact Step-1 Cycle Trapping & High-Parallelism Cubic Wall-Clock Speedup (M2, Theorems 3–4):** Proves the exact finite-$N$ deferred-decisions non-DP cycle trapping probability $p_{\mathrm{trap}}(N, d)$, universal $N/d^2$ ceiling, quantitative Schulte-Geers lower bound, and continuum limit; proves non-asymptotic trail and small-probability parallel DP collision union bounds; and analyzes the continuous parallel hazard model `hazardWallTime`, recovering vOW's $\frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$ as $\rho = m/(\theta\sqrt{N}) \to 0^+$, proving a **cubic asymptotic speedup** $\Gamma(4/3)(6N/(\theta m^2))^{1/3} \ll 1/\theta$ as $\rho \to \infty$, and separately certifying that `dimlessWallTime ρ < 1` (breaking vOW's supposed $1/\theta$ floor) for every $\rho \ge 4$.
3. **First Rigorous Finite-$N$ `O(N^{3/2}/√w)` Bounds for Both `SFP` and Literal Direct-Mapped `OW` vOW 1999 (M3–M4, Theorems 5 & 9(i)):** Directly answers Beame–Clifford–Machmouchi (2013) by proving explicit finite-$N$ sequential expected-work upper bounds $\mathrm{expWork} / p_{\mathrm{gold}} = O(N^{3/2}/\sqrt{w})$ on uniform `f : Fin N → Fin N` for both symmetric Static Fill-$w$-then-Probe (`SFP`, Theorem 5, constant $10^7$) and symmetric literal Direct-Mapped Always-Overwrite vOW 1999 (`val % w` slot array, Theorem 9(i), constant $10^{11}$).
4. **Exact Closed-Form `SFP` Continuum Yield & Algebraic Optima (M3, Theorem 6):** Proves the finite-$N$ bridge and exact continuum limit $\frac{c_1^2}{2}\big[2\phi(c_1^{-2})\phi(\beta c_1^{-2}) - \phi(c_1^{-2})^2\big]$ ($\phi(s) = \sqrt{1+2s}-1$) of `sfpFiniteYield`, the exact algebraic global minimum $\alpha_{\mathrm{collect}}^{\mathrm{SFP}}(c_1, 1) \ge \frac{3\sqrt{6}}{4} \approx 1.8371$ strictly on the $\beta = 1$ slice (uniquely at $c_1 = \sqrt{2/3}$), and the certified anchor $\alpha_{\mathrm{collect}}^{\mathrm{SFP}}(1.07, 2.20) < 1.5665$ (exact closed-form value $1.566396$, within $4.5 \times 10^{-6}$ of the exact closed-form 2-D optimum $1.566392$ at $(1.0684, 2.2056)$, saving $20.4\%$ collect work below vOW 1999's published $(2.25, 10)$ baseline $1.9678 \pm 0.0010$ and $16.8\%$ below re-optimized `OW` $1.8826 \pm 0.0013$, with read-only Phase-2 lookups).
5. **Non-Concentrating Inverse-Gaussian Slot Traffic & Universal `OW > KF` Dominance (M4, Theorems 7–8):** Proves the exact Step-1 DP basin second moment $\mathbb{E}[S_d^2] = (1 + 2\theta - \theta^2)/\theta^3$, shows that hash-slot overwrite traffic converges to a **non-degenerate Inverse Gaussian $\mathrm{IG}(1, c_1^2)$** with non-vanishing variance $1/c_1^2$ (invalidating naive mean-field $R \equiv 1$ even as $N, w \to \infty$), derives the $\chi^2_1$ downstream masking-tree limit `tSidePGF`, and proves in the 3-state single-slot CTMC model that Always-Overwrite (`OW`) and Keep-First (`KF`) have **identically equal** expected total collisions (`totOW = totKF`) while `OW` **strictly dominates** `KF` in first-hit probability (`pHitKF < pHitOW`) for all $(\beta, \lambda_a, \lambda_b, \lambda_o) > 0$, with strict Jensen amplification under $\mathrm{IG}(1, c_1^2)$ traffic.

---

## Nine Machine-Checked Theorems (`M1`–`M4`)

All nine theorems live in namespace `VowParallelCollision`, frozen in [`Challenge.lean`](Challenge.lean) (295 lines, 25.3 KiB, Mathlib-only imports, zero custom `structure`/`inductive`/`class` types) and publicly exported with complete proofs by [`Solution.lean`](Solution.lean).

| # | Milestone | Declaration | Scope Type | Main Machine-Checked Statement |
|---:|:---:|---|---|---|
| 1 | `M1` | `cayley_forest_and_abel_identities` | Classical combinatorics (new to Mathlib) | Rooted Cayley forest cardinality $T(m, k) = k(k+m)^{m-1}$ (`abelTerm`), `k = 1` specialization $n^{n-2}$ (exposing `ℕ`-truncation $1^{1-2} = 1$), and finite Abel binomial and single/joint tree-sum identities. |
| 2 | `M1` | `dp_ancestor_tree_exact_laws_and_symmetry` | Finite-$N$ RFM algorithm | Exact single (`singleTreeProb`) and joint golden-pair (`jointTreeProb`) DP ancestor-tree laws (`y ∈ D` required for `nonDPAnc`; `branchAnc` unconditional on `Fcol`), plus exact finite-$N$ $S_N$-equivariant Golden-Collision Symmetry Identity $\mathbb{E}[\frac{1}{2}\sum_{u,v}\mathrm{det}] = \frac{N-1}{2}\mathbb{E}[\mathrm{det}\,f\,u_0\,v_0 \mid f(u_0) = f(v_0)]$. |
| 3 | `M2` | `non_dp_cycle_trapping_exact_and_phase_transition` | Finite-$N$ RFM + continuum limit | Exact Step-1 trapping formula `pTrapFormula N d`, universal ceiling `pTrapFormula N d ≤ N / d²`, quantitative Schulte-Geers lower bound $1 - \sqrt{\pi/2}\,(d/\sqrt{N}) - 2d/N$, and continuum limit $\int_0^\infty u e^{-cu-u^2/2}du = 1 - c\int_0^\infty e^{-cu-u^2/2}du$. |
| 4 | `M2` | `parallel_single_dp_hazard_and_cubic_regime` | Finite-$N$ RFM + defined hazard model | Non-asymptotic trail failure sandwich & expected length $\le (N/d)(1 + L/d)$, finite-$N$ parallel DP collision union bound (informative for $m^2 d t^3 \ll N^2$), and exact limits of `hazardWallTime` / `dimlessWallTime`: classical $\frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$ as $\rho \to 0^+$, cubic $\Gamma(4/3)(6N/(\theta m^2))^{1/3}$ as $\rho \to \infty$, and $\forall \rho \ge 4,\; \mathrm{dimlessWallTime}(\rho) < 1$. |
| 5 | `M3` | `finite_N_golden_sfp_rigorous_bounds` | Finite-$N$ RFM algorithm | First rigorous finite-$N$ sequential bounds for symmetric `SFP` conditioned on $f(u) = f(v)$: two-sided `pGold` bounds (upper bound $2w(w+2K_2)/d^2$, informative for $2w(w+2K_2) < d^2$, i.e. $w < N/18$ in corollary regime), conditional expected work $\le (w+K_2)(N/d)(1+2L/d)$, and $\mathrm{expWork}/p_{\mathrm{gold}} \le 10^7 N^{3/2}/\sqrt{w}$. |
| 6 | `M3` | `sfp_continuum_closed_form_and_algebraic_optima` | Finite-$N$ bridge + continuum model | Finite-$N$ bridge `sfpFiniteYield ≤ (N/(2w)) · pGoldDP` under $f(u)=f(v)=y \in D, N-d \le L$, exact continuum limit `sfpDistYield`, exact algebraic minimum $3\sqrt{6}/4$ on the $\beta = 1$ slice ($c_1 = \sqrt{2/3}$), and certified point anchor `sfpAlphaCollect (107/100) (220/100) < 15665/10000`. |
| 7 | `M4` | `borel_inverse_gaussian_slot_traffic_and_chi2_tside` | Defined branching / continuum models | Classical Borel$(1-\theta)$ moments & Lambert-$W$ functional equation, new Step-1 DP basin second moment $(1+2\theta-\theta^2)/\theta^3$, universal scaling sandwich, $\mathrm{IG}(1, c_1^2)$ hash-slot traffic limit (mean $1$, variance $1/c_1^2$), and $\chi^2_1$ limit of `tSidePGF`. |
| 8 | `M4` | `overwrite_vs_keepfirst_dominance_and_jensen_amplification` | Defined 3-state CTMC model | Exact 3-state single-slot CTMC analysis: closed-form `pHitKF`, exact total-collision equivalence `totOW = totKF = 2 la lb · totColKernel β Λ`, strict first-hit dominance `pHitKF < pHitOW` for all $\beta, \lambda_a, \lambda_b, \lambda_o > 0$, and strict convexity / Jensen amplification under $\mathrm{IG}(1, c_1^2)$ traffic. |
| 9 | `M4` | `finite_N_vow_overwrite_and_poly_trail_equiv` | Finite-$N$ RFM + transfer lemma | (i) First rigorous finite-$N$ sequential bound $\mathrm{expWork}/p_{\mathrm{gold}}^{\mathrm{OW}} \le 10^{11} N^{3/2}/\sqrt{w}$ for symmetric literal Direct-Mapped Always-Overwrite vOW 1999 (`val % w` array); (ii) `polyMap` $q$-trail law equivalence ($qL \le t$), transposed from `quotient-rho-mixing-lean`'s `gf2_poly_twise_indep_and_qtrail_equiv`. |

---

## Empirical & Numerical Verification Highlights (`scripts/` — Distinct from Lean 4)

The companion scripts in [`scripts/`](scripts/) (`vow_single_dp_probe.py`, `vow_golden_probe.py`, `vow_theory_check.py`, and the 12-thread C++17 shared-memory CPU benchmark `vow_cpu_bench.cpp` / `vow_cpu_bench_run.py`, together with their committed JSON outputs) independently verify the exact rational finite-$N$ identities over all $N^N$ maps, validate the microscopic $\mathrm{IG}(1, c_1^2)$ and $\chi^2_1$ laws on true random mappings, evaluate the exact 1-D Fubini / `hazardWallTime` integrals (`scipy.integrate.quad`), evaluate the exact closed form for `SFP` (and `FIFO` total/locate work), compute continuum Monte-Carlo distinct-collision estimates (`M = 1,000,000`, `seed = 202601`, with explicit standard errors: 4-D for `OW` and `KF`, variable-dimension Poisson-arrival for `FIFO`) and hybrid work constants, benchmark end-to-end planted golden-collision recovery across all four exact-memory-$w$ disciplines, and test multi-core DRAM execution (`OW`, `SFP`, and 6-way `PRTL`) across SHA-256, SipHash-2-4, $16\times$ SHA-256, and inline locate modes (`paper/appendix_cpu_bench.tex`, Appendix A). **All numerical evaluations, Monte-Carlo runs, and C++17 CPU benchmarks are external to the Lean 4 kernel**; see [`PAPER.md`](PAPER.md) §6 for all seven complete empirical tables and `paper/main.tex` Appendix A for the 12-thread CPU benchmark.

### Global Continuum-Limit Optima Across Exact-Memory-$w$ Disciplines (`scripts/vow_theory_check.py`)

`SFP` entries are exact closed-form evaluations (`Nelder-Mead` on the exact Theorem 6 formula); `OW`, `KF`, and `FIFO` entries use two-stage Monte-Carlo optimization (Common Random Numbers grid search followed by an independent unbiased `M = 1,000,000`, `seed = 202601` evaluation, with `± SE` reported below; near the minima the `OW`/`KF`/`FIFO` bowls are flat to `~0.001–0.002`).

| Memory Discipline (Exact Capacity $w$ Triples) | Collect-Only / H&G ($\kappa = 0$) $\alpha_{\mathrm{col}}^*$ | Selected $(c_1^*, \beta^*)$ (H&G) | Gain vs. vOW 99 ref (`1.9678`) / tuned `OW` (`1.8826`) | Full Backtrack ($\kappa = 1$) $\alpha_{\mathrm{tot}}^*$ | Selected $(c_1^*, \beta^*)$ (Full BT) | Gain vs. vOW 1999 (`2.4370`) |
|---|---:|---|---:|---:|---|---:|
| **Keep-First (`KF`)** *(4-D MC)* | `2.2358 ± 0.0015` | $(1.55, 4.0)$ | `-13.6%` | `2.8512 ± 0.0013` | $(2.20, 4.5)$ | `-17.0%` |
| **vOW 1999 (`OW`, ref params)** *(4-D MC)* | `1.9678 ± 0.0010` | $(2.25, 10.0)$ | baseline | `2.4370 ± 0.0012` | $(2.25, 10.0)$ | baseline |
| **vOW 1999 (`OW`, re-optimized)** *(4-D MC)* | **`1.8826 ± 0.0013`** | $(1.60, 8.0)$ | **`+4.3%`** | **`2.4368 ± 0.0012`** | $(2.25, 10.5)$ | `within MC noise` |
| **Pure Fill-$w$ (`SFP`, $\beta = 1$)** *(exact closed form)* | **`1.8371`** ($3\sqrt{6}/4$) | $(\sqrt{2/3}, 1.0)$ | **`+6.6%`** | `4.5928` | $(\sqrt{2/3}, 1.0)$ | `-88.5%` |
| **Static Fill-$w$-then-Probe (`SFP`)** *(exact closed form)* | **`1.5664`** | $(1.0684, 2.2056)$ | **`+20.4%`** vs ref / **`+16.8%`** vs tuned `OW` | `2.4917` | $(2.2441, 2.8262)$ | `-2.2%` |
| **FIFO Sliding Window (`FIFO`)** *(var.-dim MC)* | **`1.5022 ± 0.0013`** | $(1.20, 4.0)$ | **`+23.7%`** (see RAM caveat) | **`2.3296 ± 0.0018`** | $(2.35, 6.0)$ *(grid edge)* | **`+4.4%`** |

### Zero-Free-Parameter Continuum Prediction vs. vOW 1999 & True Random Maps (at $c_1 = 2.25, \beta = 10$)

Total collisions / $w$ (both naive mean-field $R \equiv 1$ and $\mathrm{IG}(1, c_1^2)$) and the locate fraction are exact 1-D Fubini integrals (`scipy.integrate.quad`); distinct collisions / $w$ and expected versions use 4-D continuum Monte-Carlo (`M = 1,000,000`, `seed = 202601`), and $\alpha_{\mathrm{total}}$ is the hybrid ratio combining closed-form collect work and 1-D quadrature locate work with the 4-D MC distinct-collision denominator.

| Quantity | vOW 1999 Empirical | Naive Mean-Field ($R \equiv 1$, 1-D quad) | Our $\mathrm{IG}(1, c_1^2)$ Continuum Theory | True Random Maps ($N = 2^{22}, w = 256$) |
|---|---:|---:|---:|---:|
| Total collisions / $w$ | `1.3` | `1.2386` (`-7.3%`) | **`1.3359`** *(exact 1-D quad)* | `1.3269 ± 0.0159` |
| Distinct collisions / $w$ | `1.1` | — | **`1.1293 ± 0.0005`** *(4-D MC)* | `1.1196 ± 0.0117` (`-0.86%`) |
| Expected versions $\cdot (w/N)$ | `0.45` | — | **`0.4427 ± 0.0002`** *(4-D MC)* | `0.4570` *(E2E, $N=2^{15}, w=64$)* |
| Locate fraction of work | `20%` (`vOW4SIKE`) | — | **`19.25%`** *(exact 1-D quad)* | `19.18%` |
| Total work constant $\alpha_{\mathrm{total}}$ | `< 2.5` | — | **`2.4370 ± 0.0012`** *(4-D MC)* | `2.4662` |

---

## Honest Scope Boundaries & Modeling Caveats

Five key boundaries should be read alongside every theorem and table (detailed in [`PAPER.md`](PAPER.md) §7):

1. **Random-Function Model (RFM/ROM) Scope & Low-Memory Derandomization Frontier:** All algorithmic collision theorems operate on uniform random mappings `f : Fin N → Fin N`—the exact model of van Oorschot–Wiener (1999), Schulte-Geers (2000), Galbraith (2012), Beame–Clifford–Machmouchi (2013), Costello et al. (2020), Dinur (2020), and Kudinov–Wagner–Wambsgans (2026)—not on concrete deterministic ciphers, hash functions, or isogeny walk steps. In the low-memory regime $w \ll \sqrt{N}$, matching $q$-trail statistics via degree-$(t-1)$ polynomial maps (Theorem 9(ii), transposed from `quotient-rho-mixing-lean`) requires $t = q L_{\max} = \Theta(\sqrt{N/w})$, whose seed fits inside memory $w$ only when $w = \Omega(N^{1/3})$.
2. **Memory Architecture (`SFP` Zero-Pointer Flat Array / PRTL vs. `FIFO` Dynamic Index Overhead):** Direct-mapped vOW stores $w$ triples with zero pointer overhead. `SFP` preserves (or improves upon) this exact bit-for-bit RAM footprint by storing Phase 1 in a sorted flat array (one-time $O(w \log w)$ sort, negligible whenever $w \ll N/\log^2 N$) or a Packed Radix-Tree-List (PRTL; Trimoska–Ionica–Dequen, TCHES 2021) and executing Phase 2 with **100% read-only lookups and zero write locks**. By contrast, `FIFO` requires maintaining both a $w$-entry ring buffer and a dynamic lookup index ($\sim 1.2\text{–}1.5\times$ RAM overhead, translating to $\sim\sqrt{1.3} \approx 1.14\times$ effective $\alpha_{\mathrm{col}} \approx 1.71$ at equal bit budget—still ahead of `OW` `1.9678 ± 0.0010`, but behind `SFP` `1.5664`). Our 12-thread shared-memory CPU benchmark (`scripts/vow_cpu_bench.cpp`, Appendix A) confirms `+14.4%`–`+16.8%` equal-slot wall-clock savings for `SFP` in DRAM on SHA-256 and large-$N$ SipHash-2-4 (with 6-way local-FIFO `PRTL` within `1.0%` of `SFP`'s $\alpha_{\mathrm{col}}$ and no sort barrier) and notes that fair equal-byte RAM comparisons require bit-packed `OW` against prefix-packed `SFP`.
3. **Hansel & Gretel Crumb Overhead & Per-Discipline $\kappa$ Asymmetry ($\kappa \in [0, 1]$):** Collect-only numbers ($\alpha_{\mathrm{collect}}$) correspond to ideal zero-cost locating ($\kappa = 0$). In the idealized shared-$\kappa$ model $\alpha(\kappa) = \alpha_{\mathrm{collect}} + \kappa\,\alpha_{\mathrm{locate}}$ (`scripts/vow_theory_check.py`, Part 4D; `M = 1,000,000`, `seed = 202601` for `OW`, exact closed form for `SFP`), across the low-locate band $\kappa \in [0.05, 0.25]$, exact closed-form `SFP` at $\kappa = 0.15$ (`(1.25, 2.3)`, $\alpha(0.15) = 1.8169$) beats `OW` at `(1.80, 8.5)` ($\alpha(0.15) = 1.9816 \pm 0.0012$) by **`8.3%`** (freely optimizing both at $\kappa = 0.15$ yields `1.7992` vs. `1.9801 ± 0.0013`, a **`9.1%`** reduction). Crucially, however, our 12-thread CPU benchmark (`paper/appendix_cpu_bench.tex`, Appendix A) shows that **zero-table-RAM per-core** 64-crumb Hansel & Gretel (Costello et al., PKC 2020; caching crumbs only along the live trail while re-walking the stored trail from $x_0'$) does **not** share a single $\kappa$: at $N = 2^{30}, w = 2^{20}$ (SHA-256), we measure $\kappa_{\mathrm{OW}} = 0.57$, $\kappa_{\mathrm{PRTL}} = 0.66$, and $\kappa_{\mathrm{SFP}} = 0.85$ (because `SFP`'s Phase-1$\times$Phase-1 pairs lack live crumbs on *either* trail), leaving `SFP` `4.6%` behind `OW` (`-2.3%` in $\alpha_{\mathrm{tot}}$) while 6-way `PRTL` leads by `+5.9%` (`+2.7%` under full backtracking). Reaching the $\kappa \in [0.05, 0.25]$ low-locate regime therefore requires table-stored crumbs (counted in the RAM budget) or a setting where locate cost is subdominant.
4. **Small-$w$ Finite-Cutoff Sensitivity & Optimal Cutoff Law ($c_3^* = \ln(c_1^2 w)$):** Using vOW's hardcoded $c_3 = 20$ with `SFP`'s smaller $c_1 = 1.07$ inflates collect work by $+c_3/(c_1^2 w)$ at tiny $w$ ($+27.3\%$ at $w = 64$). Applying the optimal finite-$w$ cutoff $c_3^* = \ln(c_1^2 w)$ ($c_3^* = \ln(1.07^2 \times 64) \approx 4.29$ at $w = 64$; end-to-end simulations run at $c_3 = 4.5$) reduces end-to-end `SFP` collect work at $w = 64$ from `2.3660 ± 0.2145` to `1.7592 ± 0.1449` (a `25.6%` drop vs. un-tuned `SFP` and `17.8%` below `OW (2.25, 10)`'s `2.1407 ± 0.1647`), while at cryptographic memory ($w \ge 2^{20}$) the cutoff penalty $\ln(c_1^2 w)/(c_1^2 w) < 1.5 \times 10^{-5}$ vanishes.
5. **Exact Separation of Formal Finite-$N$ Bounds vs. Companion Continuum Numerics & 2-D Optimality:**
   - Theorems 5 and 9(i) prove explicit **sequential** finite-$N$ upper bounds $O(N^{3/2}/\sqrt{w})$ (constants $10^7$ and $10^{11}$, with no internal `/m` parallel factor) rather than convergence of finite-$N$ literal `OW` to the 4-D continuum Monte-Carlo constant `2.4370 ± 0.0012`.
   - Theorem 6(iii) proves exact algebraic optimality ($3\sqrt{6}/4$) strictly on the $\beta = 1$ slice, while Theorem 6(iv) certifies a point upper bound at the anchor $(1.07, 2.20)$ (`< 1.5665`); two-dimensional optimality of the exact closed form `sfpAlphaCollect` (`1.566392` at `(1.0684, 2.2056)`) and comparisons against vOW's 4-D continuum Monte-Carlo baseline `1.9678 ± 0.0010` are external to Lean.
   - Cryptographic scope: these improvements apply to generic golden-collision / MITM / isogeny path-finding and massive-parallel single-collision search; they do **not** weaken 128-bit tweaked hash-based signatures such as SLH-DSA-128s (127 bits, Kudinov–Wagner–Wambsgans `ePrint 2026/2626`).

---

## Repository Structure & Verification

```text
├── Challenge.lean                                      # Frozen 9-theorem spec (295 lines, Mathlib-only)
├── Solution.lean                                       # Public export of all 9 compared theorems
├── VowParallelCollision/
│   ├── Defs.lean                                       # Exact definitional mirror + foundational lemmas
│   ├── M1_CayleyForestAndSymmetry.lean                 # Theorems 1–2 entry point
│   ├── M1/{CayleyForest,DPAncestorTrees,Symmetry}.lean
│   ├── M2_SingleDPAndCubicRegime.lean                  # Theorems 3–4 entry point
│   ├── M2/{CycleTrappingExact,CycleTrappingPhase,HazardCubicRegime,ParallelDPBounds}.lean
│   ├── M3_GoldenSFPBoundsAndOptima.lean                # Theorems 5–6 entry point
│   ├── M3/{AlgebraicOptima,CondTrailWork,GoldenSFPLowerBound,JointTreeStirling,SFPContinuumLimit}.lean
│   ├── M4_InverseGaussianAndLiteralVOW.lean            # Theorems 7–9 entry point
│   └── M4/{BorelAndIGTraffic,LiteralVOWOverwrite,OverwriteCTMC,PolyTrailEquiv}.lean
├── scripts/
│   ├── vow_single_dp_probe.py                          # Single-collision DP & high-m cubic probe
│   ├── vow_golden_probe.py                             # Golden-collision census & end-to-end recovery
│   ├── vow_theory_check.py                             # Exact rational brute force, 1-D quad & 4-D MC
│   ├── vow_cpu_bench.cpp                               # 12-thread C++17 CPU benchmark (OW / SFP / PRTL)
│   ├── vow_cpu_bench_run.py                            # Interleaved multi-core CPU benchmark runner
│   └── vow_*_results.json                              # Committed reproducible probe, theory & CPU bench outputs
├── paper/
│   ├── main.tex / appendix_cpu_bench.tex               # Full LaTeX manuscript + 2-page CPU benchmark appendix
│   ├── figures/                                        # Publication figures (incl. fig_vow_cpu_bench.pdf)
│   ├── tables/                                         # Generated LaTeX tables
│   └── scripts/                                        # make_figures_and_tables.py, make_cpu_bench_appendix.py
├── comparator.json                                     # Palomar Comparator configuration
├── formalization.yaml                                  # Palomar Registry v0.4 metadata
├── PAPER.md                                            # Full technical paper & all 7 verified tables
├── CITATION.cff / .zenodo.json                         # Software citation metadata
└── lakefile.toml / lean-toolchain                      # Lean 4.35.0 + Mathlib
```

### Build & Mechanical Check

```bash
lake build --wfail
lake comparator --config comparator.json --paranoid
# Fallback when bubblewrap (`bwrap`) or unprivileged user namespaces are unavailable locally:
# lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Local verification confirms 0 errors and 0 warnings under `lake build --wfail` (with `warn.sorry = false` scoped solely to the statement-only specification `Challenge.lean`, which holds the 9 theorem signatures with `sorry`), zero `sorry`/`admit`/`native_decide` across all 22 proof and export modules, axiom footprint strictly `[propext, Classical.choice, Quot.sound]` on all nine compared declarations, and `Your solution is okay!` across all six paranoid Comparator kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) on all nine theorems via `comparator.json` (run locally with `--inadvisably-no-sandbox` because `bwrap` / unprivileged user namespaces were unavailable on the local build host, separate from Palomar Registry's recorded sandboxed verification).

---

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, with substantial assistance from AI agents (Gemini and Claude) under author direction to explore proof strategies, draft Lean 4 proofs and companion simulation scripts, and audit edge cases. All nine theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against frozen `Challenge.lean` via multi-kernel `lake comparator --paranoid` (separate from Palomar Registry's recorded sandboxed verification).

---

## References

1. P. Flajolet and A. M. Odlyzko, *Random Mapping Statistics*, Advances in Cryptology — EUROCRYPT '89, LNCS **434**, pp. 329–354 (1990). [`doi:10.1007/3-540-46885-4_34`](https://doi.org/10.1007/3-540-46885-4_34)
2. P. C. van Oorschot and M. J. Wiener, *Parallel Collision Search with Cryptanalytic Applications*, Journal of Cryptology **12**(1), 1–28 (1999). [`doi:10.1007/PL00003816`](https://doi.org/10.1007/PL00003816)
3. E. Schulte-Geers, *Collision Search in a Random Mapping: Some Asymptotic Results*, 4th Workshop on Elliptic Curve Cryptography (ECC 2000), Essen, invited talk slides (2000).
4. S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, Chapter 14 (2012). [`doi:10.1017/CBO9781139012843`](https://doi.org/10.1017/CBO9781139012843)
5. P. Beame, R. Clifford, and W. Machmouchi, *Element Distinctness, Frequency Moments, and Sliding Windows*, FOCS 2013, pp. 290–299 (2013). [`doi:10.1109/FOCS.2013.39`](https://doi.org/10.1109/FOCS.2013.39)
6. C. Costello, P. Longa, M. Naehrig, J. Renes, and F. Virdia, *Improved Classical Cryptanalysis of SIKE in Practice*, PKC 2020, LNCS **12111**, pp. 505–534; IACR ePrint 2019/298 (2020). [`doi:10.1007/978-3-030-45388-6_18`](https://doi.org/10.1007/978-3-030-45388-6_18)
7. I. Dinur, *Tight Time-Space Lower Bounds for Finding Multiple Collision Pairs and Their Applications*, EUROCRYPT 2020, LNCS **12105**, pp. 405–434 (2020). [`doi:10.1007/978-3-030-45721-1_15`](https://doi.org/10.1007/978-3-030-45721-1_15)
8. M. Trimoska, S. Ionica, and G. Dequen, *Time-Memory Analysis of Parallel Collision Search Algorithms*, IACR TCHES **2021**(2), 254–274; IACR ePrint 2017/581 (2021). [`doi:10.46586/tches.v2021.i2.254-274`](https://doi.org/10.46586/tches.v2021.i2.254-274)
9. M. Kudinov, B. Wagner, and E. Wambsgans, *The Exact Bit Security of Hash-Based Signatures*, IACR Cryptology ePrint Archive 2026/2626 (2026). [`ePrint 2026/2626`](https://eprint.iacr.org/2026/2626)
10. J. C. Tanner, *A Derivation of the Borel Distribution*, Biometrika **48**(1–2), 222–224 (1961). [`doi:10.1093/biomet/48.1-2.222`](https://doi.org/10.1093/biomet/48.1-2.222)

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).
