# Rigorous Theory of van Oorschot–Wiener Parallel Collision and Golden-Collision Search

**Author:** Saurabh Kumar ([ORCID 0009-0004-7944-3492](https://orcid.org/0009-0004-7944-3492))  
**Date:** December 2026  
**Repository:** [`sorukumar/vow-parallel-collision-lean`](https://github.com/sorukumar/vow-parallel-collision-lean)  
**Artifact:** Machine-checked Lean 4 (`v4.35.0` + Mathlib) formalization (9 theorems across 4 milestones, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), accompanied by reproducible Python numerical and exact-rational verification scripts in [`scripts/`](scripts/).

---

## Abstract

van Oorschot and Wiener's parallel distinguished-point (DP) collision and golden-collision algorithms (*J. Cryptology* 12(1), 1999) underpin classical cryptanalytic cost estimates for generic claw-finding, meet-in-the-middle (MITM) attacks, double encryption, isogeny path-finding (`vOW4SIKE`), and parallel elliptic-curve discrete logarithm search. Yet for 27 years, both their single-collision runtime formula ($\frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$) and their golden-collision tradeoff ($T \sqrt{w} \approx 2.5 N^{3/2}/m$, $c_1 = 2.25$, $c_2 = 10$, $1.3 w$ total / $1.1 w$ distinct collisions, $0.45 N/w$ versions, $20\%$ locate work) have remained heuristic and simulation-fitted, with Beame, Clifford, and Machmouchi (FOCS 2013) noting that *"it is unclear whether this can ever be made rigorous."*

Working in the **uniform random-function model (RFM/ROM)** (`f : Fin N → Fin N`) together with explicitly defined continuum, branching, and continuous-time Markov chain (CTMC) models, we present a complete, sorry-free Lean 4 formalization of nine theorems across four milestones (`M1`–`M4`):

1. **Exact Finite-$N$ DP Ancestor-Tree Laws & Golden-Collision Symmetry (Theorems 1–2, `M1`):** Formalizing rooted Cayley forest counts $T(m, k) = k(k+m)^{m-1}$ and finite Abel identities from scratch (classical combinatorics not yet in Mathlib), we prove exact finite-$N$ single and joint golden-pair DP ancestor-tree distributions (exposing the necessary $y \in D$ condition for `nonDPAnc` and its unconditional `branchAnc` analogue on `Fcol`) and establish vOW's heuristic $\frac{2}{N}\mathbb{E}[\text{distinct collisions}]$ as an exact finite-$N$ $S_N$-equivariant identity with factor $\frac{2}{N-1}$.
2. **Non-DP Cycle Trapping & High-Parallelism Cubic Speedup (Theorems 3–4, `M2`):** We prove the exact finite-$N$ Step-1 non-DP cycle trapping probability $p_{\mathrm{trap}}(N, d)$, explicit universal ceiling $N/d^2$, quantitative Schulte-Geers lower bound, and continuum integral limit; non-asymptotic trail and small-probability parallel DP union bounds; and exact two-regime limits of the continuous parallel hazard model `hazardWallTime`, recovering vOW's $\frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$ as $\rho = m/(\theta\sqrt{N}) \to 0^+$ while proving a **cubic speedup** $\Gamma(4/3)(6N/(\theta m^2))^{1/3} \ll 1/\theta$ that breaks vOW's $+1/\theta$ wall-clock floor for all $\rho \ge 4$.
3. **First Rigorous Finite-$N$ `SFP` Bounds & Exact Continuum Closed Form (Theorems 5–6, `M3`):** We prove the first rigorous finite-$N$ sequential $O(N^{3/2}/\sqrt{w})$ expected work-per-collision upper bound (with two-sided `pGold` bounds) for symmetric Static Fill-$w$-then-Probe (`SFP`) on uniform `f : Fin N → Fin N`; prove the finite-$N$ bridge and exact continuum closed form $\frac{c_1^2}{2}[2\phi(c_1^{-2})\phi(\beta c_1^{-2}) - \phi(c_1^{-2})^2]$ ($\phi(s) = \sqrt{1+2s}-1$) for `sfpFiniteYield`; establish the exact algebraic global minimum $3\sqrt{6}/4 \approx 1.8371$ strictly on the $\beta = 1$ slice ($c_1 = \sqrt{2/3}$); and certify the anchor $\alpha_{\mathrm{collect}}^{\mathrm{SFP}}(1.07, 2.20) < 1.5665$ (within $4.5 \times 10^{-6}$ of the exact closed-form 2-D optimum $1.566392$, saving $20.4\%$ ($\approx 0.33$ bits) below vOW 1999's published $(2.25, 10)$ baseline $1.9678 \pm 0.0010$ and $16.8\%$ ($\approx 0.27$ bits) below re-optimized `OW` ($1.8826 \pm 0.0013$) with zero Phase-2 writes).
4. **Inverse-Gaussian Slot Traffic, `OW > KF` Dominance & Literal vOW Finite-$N$ Proof (Theorems 7–9, `M4`):** We prove the Step-1 DP basin second moment $\mathbb{E}[S_d^2] = (1+2\theta-\theta^2)/\theta^3$, show that hash-slot overwrite traffic converges to a **non-degenerate Inverse Gaussian $\mathrm{IG}(1, c_1^2)$** with non-vanishing variance $1/c_1^2$ (refuting naive mean-field $R \equiv 1$ even in the $N, w \to \infty$ limit), derive the $\chi^2_1$ downstream masking-tree limit `tSidePGF`, prove in the 3-state single-slot CTMC model that `OW` and `KF` yield **identical** expected total collisions while `OW` **strictly dominates** `KF` in first-hit probability for all $(\beta, \lambda_a, \lambda_b, \lambda_o) > 0$ with strict Jensen amplification under $\mathrm{IG}(1, c_1^2)$ traffic, establish the first rigorous finite-$N$ sequential $O(N^{3/2}/\sqrt{w})$ bound for symmetric **literal Direct-Mapped Always-Overwrite vOW 1999** (`val % w` slot table), and prove a `polyMap` $q$-trail transfer lemma ($qL \le t$, transposed from `quotient-rho-mixing-lean`) delineating the $w = \Omega(N^{1/3})$ low-memory derandomization frontier.

In companion Python scripts (`scripts/`), evaluating the resulting continuum model with zero free parameters (exact 1-D Fubini quadrature for `OW`/`KF` total collisions and locate work, closed forms for `FIFO`, 4-D continuum Monte-Carlo for `OW`/`KF` distinct collisions, and variable-dimension Poisson-arrival continuum Monte-Carlo for `FIFO` with `M = 1,000,000`, `seed = 202601`) reproduces vOW 1999's two-significant-figure empirical fits to within `3.8%` (worst case `19.25%` vs. `20%`; `1.3359 w`, `1.1293 ± 0.0005 w`, `0.4427 ± 0.0002 N/w`, `19.25%` locate, and `2.4370 ± 0.0012` total work vs. vOW's empirical `1.3`, `1.1`, `0.45`, `20%`, and `< 2.5`), agrees with our own single-version random-map measurements at $N = 2^{22}, w = 256$ to within `1.2%`, and confirms all microscopic and end-to-end predictions on true random mappings. We separate machine-checked theorems from numerical/Monte-Carlo verification throughout and state five concrete scope boundaries explicitly.

---

## 1. Cryptographic Context, Literature Audit, and Model Architecture

### 1.1 State of Rigorous vs. Heuristic Proofs (1990–2026)

| Reference | Model & Scope | What Was Rigorously Proved | Unproved / Heuristic Gap Addressed Here |
|---|---|---|---|
| **Flajolet & Odlyzko** (EUROCRYPT '89 / LNCS 434, 1990) | True uniform random mapping $f : [N] \to [N]$ | Asymptotic statistics of components, cycles, tails, trees, and predecessors via singularity analysis. | No distinguished points, no DP-conditioned finite-$N$ golden-pair laws, no parallel search or hash-table overwrites. |
| **van Oorschot & Wiener** (*J. Cryptology* 12(1), 1999) | §§3–4: Parallel DP single-collision & golden-collision search ($m$ cores, $w$ slots, $\theta = c_1\sqrt{w/N}$, $c_2 w$ DPs/version, $L_{\max} = c_3/\theta$) | Algorithm design and heuristic scaling $T_{\mathrm{single}} \approx \frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$ and $T_{\mathrm{gold}} \approx \frac{2.5}{m}\sqrt{N^3/w}$. | **§3:** Ignores non-DP cycle trapping and assumes an unconditional $+1/\theta$ detection delay. **§4:** Explicitly simulation-fitted (`2.25`, `10w`, `1.3w`, `1.1w`, `0.45 N/w`, `20%`, `< 2.5`); no proof of $O(N^{3/2}/\sqrt{w})$ or any constant. |
| **Schulte-Geers** (ECC 2000 invited talk slides) | Random mapping $f : [N] \to [N]$ with DP density $\theta$ | Asymptotic observation that DP heuristics fail when $\theta = o(1/\sqrt{N})$ due to non-DP cycle trapping. | Unpublished workshop slides; no exact finite-$N$ formula, no quantitative two-sided bounds, no cubic parallel regime, no golden-collision analysis. |
| **Galbraith** (*Mathematics of Public Key Cryptography*, Ch. 14, 2012) | Textbook treatment of distributed DP-$\rho$ and vOW MITM | Explicitly labels distributed DP-$\rho$ open (p. 298: *"It is an open problem to give a rigorous analysis of the distributed rho method"*). | Records vOW §4 golden-collision constants ($2.25$, $2.5$) as heuristic (p. 319) and assumes the $+1/\theta$ floor. |
| **Beame, Clifford & Machmouchi** (FOCS 2013, `arXiv:1309.3690`) | Element distinctness & time–space tradeoffs | Rigorous $O(N^{3/2}/\sqrt{w})$ bound via a **different deterministic algorithm** that abandons DP walks. | Explicitly writes (p. 6): *"Their heuristic argument suggests a bound of $O(n^{3/2}/k^{1/2})$ function iterations, though **it is unclear whether this can ever be made rigorous**."* |
| **Trimoska, Ionica & Dequen** (IACR TCHES 2021; `ePrint 2017/581`) | Time–memory tradeoffs for parallel DP collision search + PRTL | Optimizes lookup/storage cost via Packed Radix-Tree-List (PRTL) prefix compression. | Inherits vOW 1999's heuristic collision count and $\frac{1}{m}\sqrt{\pi N/2} + \frac{1}{\theta}$ framework unchanged; PRTL directly enables zero-pointer `SFP` Phase-1 storage. |
| **Costello, Longa, Naehrig, Renes & Virdia** (PKC 2020; `ePrint 2019/298`; `vOW4SIKE`) | Practical vOW golden-collision search + Hansel & Gretel crumbs | C/OpenMP engineering, crumb-assisted locating, multi-core synchronization, quantum-vs-classical comparison. | Hardcodes vOW 1999's empirical constants (`2.5`, `1.3 w`, `1.1 w`, `0.45 N/w`, `20%` locate) and keeps $(2.25, 10)$ un-reoptimized under Hansel & Gretel; no proof of any constant. |
| **Dinur** (EUROCRYPT 2020) | Unconditional time–space lower bounds for multi-collision search | Proves $T^2 S = \tilde{\Omega}(C^2 N)$ up to polylogarithmic factors. | Lower bound up to polylog factors only; does not establish upper bounds or exact constants for vOW DP walks (we do not claim constant-level matching tightness). |
| **Kudinov, Wagner & Wambsgans** (`ePrint 2026/2626`, Lean 4) | Exact bit security of XMSS & SLH-DSA-128s (query vs. RAM accounting) | Machine-checked tight ROM bounds in Lean 4 (XMSS-128 = 127 bits RAM vs. 122 bits query; SLH-DSA-128s = 127 bits). | Methodological Lean 4 precedent in ROM cryptanalysis; parallel RAM-bounded collision search is orthogonal and does **not** weaken tweaked multi-target hash-based signatures like SLH-DSA-128s. |
| **`quotient-rho-mixing-lean`** (2026, Lean 4.35.0) | Quotient Pollard-$\rho$ on $(\mathbb{Z}/r\mathbb{Z})/\Lambda$ in the standard model | Non-reversible $L^2(\mu_{\mathrm{orb}})$ contraction + `polyHash` short-trail ($L = \Theta(\ln r)$) DP collision bound. | Requires $\theta \ge 1/\ln r$ and $\tilde{O}(\sqrt{N})$ memory; cannot treat low memory $w \ll \sqrt{N}$, non-DP trapping, golden collisions, or overwrites. (Lineage disclosed explicitly below.) |

### 1.2 Explicit Model-vs-Algorithm Separation & Lineage Disclosure

To maintain strict fidelity between prose and formal statements, every claim in this paper falls into one of four cleanly separated layers:

| Layer | Exact Scope | Declarations / Artifacts |
|---|---|---|
| **(A) Finite-$N$ Uniform Random-Function Algorithm (`f : Fin N → Fin N`)** | Direct, unapproximated combinatorial and probabilistic theorems over the finite space `Fin N → Fin N` (with literal `trailLen`, `sfpDetects`, and `val % w` direct-mapped `owDetects`). | **Thm 2** (all 4 conjuncts), **Thm 3(i)–(iii)**, **Thm 4(i)–(ii)**, **Thm 5** (all 4 conjuncts), **Thm 6(i)**, **Thm 9(i)** (all 3 conjuncts). |
| **(B) Exact Analyses of Defined Continuum / Branching / CTMC Models** | Machine-checked proofs about explicitly defined analytical objects (`hazardWallTime`, `dimlessWallTime`, `sfpDistYield`, `sfpAlphaCollect`, `borelPMF`, `step1BasinPMF`, `igDensity`, `tSidePGF`, `owCTMC`, `owFullCTMC`, `pHitOW`, `pHitKF`, `totColKernel`). | **Thm 3(iv)**, **Thm 4(iii)–(vi)**, **Thm 6(ii)–(iv)**, **Thm 7** (all 3 parts), **Thm 8** (all 2 parts). |
| **(C) Classical Combinatorics & Transposed Transfer Lemma** | Supporting foundations formalized cleanly in Lean 4 without claiming classical or prior work as new mathematics. | **Thm 1** (classical Cayley 1889 / Rényi 1959 / Abel rooted forests, not yet in Mathlib); **Thm 9(ii)** (`polyMap` $q$-trail transfer lemma, transposed from `quotient-rho-mixing-lean`). |
| **(D) Companion Numerical, Monte-Carlo & CPU Benchmark Verification (Outside Lean)** | Exact-rational brute force (`fractions.Fraction`), exact closed-form `SFP` optimization (`1.566392`) and `FIFO` total/locate work, exact 1-D adaptive quadrature (`scipy.integrate.quad` for `hazardWallTime` and `OW`/`KF` total/locate Fubini integrals `1.3359 w`, `19.25%`), continuum Monte-Carlo evaluation (`M = 1,000,000`, `seed = 202601`: 4-D for `OW`/`KF` distinct collisions `1.1293 ± 0.0005 w`, variable-dimension Poisson-arrival for `FIFO`, plus hybrid ratios `1.9678 ± 0.0010`, `2.4370 ± 0.0012`), true random-map benchmarks, and a 12-thread shared-memory C++17 CPU benchmark (`OW`, `SFP`, 6-way `PRTL` across SHA-256, SipHash-2-4, $16\times$ SHA-256, and inline locate modes). | [`scripts/vow_single_dp_probe.py`](scripts/vow_single_dp_probe.py), [`scripts/vow_golden_probe.py`](scripts/vow_golden_probe.py), [`scripts/vow_theory_check.py`](scripts/vow_theory_check.py), [`scripts/vow_cpu_bench.cpp`](scripts/vow_cpu_bench.cpp), [`scripts/vow_cpu_bench_run.py`](scripts/vow_cpu_bench_run.py), committed `scripts/vow_*_results.json` (Section 6), and [`paper/appendix_cpu_bench.tex`](paper/appendix_cpu_bench.tex). |

**Lineage disclosure with `quotient-rho-mixing-lean`:** Both repositories share the helper definition `unifProb` verbatim; `polyMap` in [`Challenge.lean`](Challenge.lean) is a simplified specialization of `polyHash`; and Theorem 9(ii) (`finite_N_vow_overwrite_and_poly_trail_equiv`, second conjunct) is a **theorem-level transposition** of `quotient-rho-mixing-lean`'s `gf2_poly_twise_indep_and_qtrail_equiv` from $\phi$-quantized orbit Pollard-$\rho$ steps to direct iteration of a degree-$< t$ polynomial self-map over a finite field $F$ ($q L \le t$). Theorems 1–8 and Theorem 9(i) are mathematically disjoint from `quotient-rho-mixing-lean`.

---

## 2. Milestone M1: Exact Cayley–Abel Forest Laws & Golden-Collision Symmetry (Theorems 1–2)

Throughout, fix $N \ge 1$ and distinguished-point set $D = \{x \in \mathrm{Fin}\,N : x.\mathrm{val} < d\}$ of size $d$ ($M = N - d$ non-DP vertices). Under the Step-1 vOW walk convention, a trail from any start $x_0$ takes at least one step (`trailLen d f L x₀` checks `(f x).val < d`, so trails starting on a DP still advance one step before testing $D$).

### Theorem 1 (`VowParallelCollision.cayley_forest_and_abel_identities`)
*Status: Classical combinatorics (Cayley 1889, Rényi 1959, Abel) formalized from scratch because it is not yet in Mathlib.*

Defining `abelTerm m k := if m = 0 then 1 else k * (k + m)^(m - 1)` and `isRootedForest p` (every $x \in \mathrm{Fin}\,m$ reaches the $k$-element root set $\{m, \dots, m + k - 1\}$ under iterated `forestStep p`), Theorem 1 proves five exact finite identities:
1. $|\{p : \mathrm{Fin}\,m \to \mathrm{Fin}(m + k) \mid \mathrm{isRootedForest}\,p\}| = \mathrm{abelTerm}\,m\,k$ for all $m, k \in \mathbb{N}$ (proved via layer-decomposition strong induction and `add_pow`).
2. The $k = 1$ Cayley specialization: for all $n \ge 1$, $|\{p : \mathrm{Fin}(n - 1) \to \mathrm{Fin}\,n \mid \mathrm{isRootedForest}\,p\}| = n^{n - 2}$ (retained explicitly to expose Lean's `ℕ`-subtraction convention $1^{1-2} = 1^0 = 1$ at $n = 1$, which matches the single-vertex rooted-tree count cleanly across all subsequent formulas).
3. Finite Abel binomial identity: $\sum_{j=0}^m \binom{m}{j}\,\mathrm{abelTerm}(j, x)\,\mathrm{abelTerm}(m - j, y) = \mathrm{abelTerm}(m, x + y)$.
4. Single-tree normalization ($1 \le d < N$, $M = N - d$): $\sum_{k=1}^M \binom{M-1}{k-1} k^{k-2} (N - k)^{M - k} = N^{M - 1}$.
5. Joint golden-pair normalization ($1 \le d$, $d + 2 \le N$, $M = N - d$): $\sum_{k_1=1}^{M-1}\sum_{k_2=1}^{M-k_1} \binom{M-2}{k_1-1}\binom{M-1-k_1}{k_2-1} k_1^{k_1-2} k_2^{k_2-2}(N - k_1 - k_2)^{M - k_1 - k_2} = N^{M - 2}$.

### Theorem 2 (`VowParallelCollision.dp_ancestor_tree_exact_laws_and_symmetry`)
Over uniform random mappings $f : \mathrm{Fin}\,N \to \mathrm{Fin}\,N$, define the non-DP ancestor set `nonDPAnc d f u` of vertices reaching $u$ through non-DP intermediates and the collision-disjoint branch ancestor set `branchAnc d f u v` of vertices reaching $u$ before hitting $D$, $u$, or $v$. Theorem 2 proves four exact finite-$N$ laws extending Flajolet–Odlyzko (1990) to DP-truncated trees:
1. **Exact Single Non-DP Ancestor Law:** For $1 \le d < N$, $u \notin D$, and $1 \le k \le M = N - d$,
   $$\Pr_f\big(|\mathrm{nonDPAnc}(d, f, u)| = k\big) = \mathrm{singleTreeProb}(N, d, k) := \binom{M-1}{k-1}\frac{k^{k-2}(N-k)^{M-k}}{N^{M-1}}.$$
2. **Exact Joint Golden-Pair Law on `Fyy` (`y ∈ D`):** For distinct $u, v \notin D$, $y \in D$, and $k_1, k_2 \ge 1$ with $k_1 + k_2 \le M$, conditioned on $F_{yy} = \{f : f(u) = y \wedge f(v) = y\}$,
   $$\Pr_f\big(|\mathrm{nonDPAnc}(u)| = k_1 \wedge |\mathrm{nonDPAnc}(v)| = k_2 \;\big|\; F_{yy}\big) = \mathrm{jointTreeProb}(N, d, k_1, k_2) := \frac{\binom{M-2}{k_1-1}\binom{M-1-k_1}{k_2-1} k_1^{k_1-2} k_2^{k_2-2}(N-k_1-k_2)^{M-k_1-k_2}}{N^{M-2}}.$$
   *Structural necessity of $y \in D$:* The hypothesis $y.\mathrm{val} < d$ is strictly necessary for `nonDPAnc`—if $y \notin D$, the forward orbit from $y$ can re-enter $T(u)$ or $T(v)$, breaking independent tree factorization (verified by counterexample at $N = 5, d = 2$).
3. **Unconditional Joint Golden-Pair Law on `Fcol` (`branchAnc`):** Removing the $y \in D$ restriction, conditioned on $F_{\mathrm{col}} = \{f : f(u) = f(v)\}$ (so $y = f(u)$ is free across all $N$ states), $(|\mathrm{branchAnc}(d, f, u, v)|, |\mathrm{branchAnc}(d, f, v, u)|)$ has the **exact same** joint law `jointTreeProb N d k₁ k₂`.
4. **Exact Finite-$N$ Golden-Collision Symmetry Identity:** For $N \ge 2$ and any detector $\mathrm{det} : (\mathrm{Fin}\,N \to \mathrm{Fin}\,N) \to \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathbb{R}$ supported on collisions ($\mathrm{det}\,f\,u\,v \neq 0 \implies u \neq v \wedge f(u) = f(v)$) and equivariant under $S_N$ conjugation ($\mathrm{det}(\sigma \circ f \circ \sigma^{-1})(\sigma u)(\sigma v) = \mathrm{det}\,f\,u\,v$), for any distinct $u_0 \neq v_0$,
   $$\mathbb{E}_f\!\left[\frac{1}{2}\sum_{u, v} \mathrm{det}(f, u, v)\right] = \frac{N - 1}{2}\,\mathbb{E}_f\big[\mathrm{det}(f, u_0, v_0) \mid f(u_0) = f(v_0)\big].$$
   Notably, $S_N$-equivariance alone suffices (symmetry $\mathrm{det}\,f\,u\,v = \mathrm{det}\,f\,v\,u$ is not required as a hypothesis, though when symmetric the LHS counts unordered detected collisions), turning vOW 1999's heuristic $\frac{2}{N}$ factor into the exact finite-$N$ factor $\frac{2}{N-1}$.

---

## 3. Milestone M2: Non-DP Cycle Trapping & High-Parallelism Cubic Speedup (Theorems 3–4)

### Theorem 3 (`VowParallelCollision.non_dp_cycle_trapping_exact_and_phase_transition`)
A trail starting at $x_0$ is trapped (`isTrapped d f x₀`) if $f^t(x_0) \notin D$ for all $t \ge 1$. Crediting Schulte-Geers (ECC 2000) for identifying the asymptotic $\theta = o(1/\sqrt{N})$ trapping obstruction, Theorem 3 makes the phenomenon exact and non-asymptotic:
1. **Exact Finite-$N$ Deferred-Decisions Formula:** For all $1 \le N$ and $0 \le d \le N$,
   $$\Pr_{(f, x_0)}[\mathrm{isTrapped}(d, f, x_0)] = \mathrm{pTrapFormula}(N, d) := \frac{N-d}{N}\sum_{k=1}^{N-d}\!\left(\prod_{j=1}^{k-1}\frac{N-d-j}{N}\right)\!\frac{k}{N} + \frac{d}{N}\sum_{k=2}^{N-d+1}\!\left(\prod_{j=1}^{k-1}\frac{N-d-j+1}{N}\right)\!\frac{k-1}{N}.$$
   The two branches capture the Step-1 convention exactly: if $x_0 \notin D$, returning to $x_0$ traps the walk ($k$ revisit targets), whereas if $x_0 \in D$, returning to $x_0$ hits $D$ and is not trapped ($k - 1$ revisit targets).
2. **Universal Explicit Ceiling:** For all $1 \le d \le N$, $\mathrm{pTrapFormula}(N, d) \le N/d^2 = 1/c^2$ (proved via zero-loss geometric bounding `(1 - d^2/N^2)(N/d^2) ≤ N/d^2`; asymptotic sharpness $\mathrm{ratio} \to 1^-$ as $c \to \infty$ is a numerical remark supported by Mills' expansion $1 - 3/c^2 + O(c^{-4})$ and is not formalized).
3. **Quantitative Schulte-Geers Lower Bound:** For all $1 \le N$ and $d \le N$,
   $$1 - \sqrt{\frac{\pi}{2}}\,\frac{d}{\sqrt{N}} - \frac{2d}{N} \le \mathrm{pTrapFormula}(N, d),$$
   which is equality-tight at $d = 0$ and shows trapping approaches $1$ linearly whenever $d \ll \sqrt{N}$.
4. **Continuum Phase-Transition Limit:** As $N \to \infty$ with $d(N)/\sqrt{N} \to c > 0$,
   $$\mathrm{pTrapFormula}(N, d(N)) \longrightarrow \int_0^\infty u e^{-cu - u^2/2}\,du = 1 - c\int_0^\infty e^{-cu - u^2/2}\,du = 1 - c\sqrt{\frac{\pi}{2}}\,e^{c^2/2}\mathrm{erfc}\!\left(\frac{c}{\sqrt{2}}\right).$$

### Theorem 4 (`VowParallelCollision.parallel_single_dp_hazard_and_cubic_regime`)
Theorem 4 combines finite-$N$ algorithmic bounds on `f : Fin N → Fin N` with an exact two-regime analysis of the continuous parallel detection-delay hazard model:
1. **Non-Asymptotic Trail Failure Sandwich & Expected Length (Finite-$N$ RFM):** For $1 \le d \le N$ and $1 \le L$,
   $$\mathrm{pTrapFormula}(N, d) \le \Pr[\neg\,\mathrm{trailHitsDP}(d, L, f, x_0)] \le \mathrm{pTrapFormula}(N, d) + \left(1 - \frac{d}{N}\right)^L,$$
   $$\mathbb{E}[\mathrm{trailLen}(d, f, L, x_0)] \le \frac{N}{d}\left(1 + \frac{L}{d}\right).$$
   Equating the two failure terms $e^{-c_3} \approx 1/c^2$ yields the heuristic optimal single-collision cutoff $c_3^* \approx 2\ln c$ (verified in Table 6.3, cutting steps by $19\%$ at $c = 8$).
2. **Finite-$N$ Parallel DP Collision Union Bound (Small-Probability Window $m^2 d t^3 \ll N^2$):** For $m$ parallel walks run for $t \ge 1$ steps,
   $$\Pr[\exists\,i \neq j,\;\exists\,u, v,\;\mathrm{trailsCollideAt}(d, t, f, x_i, x_j, u, v)] \le \binom{m}{2}\frac{1}{N}\sum_{s_1, s_2 < t}\!\left(1 - \left(1 - \frac{d}{N}\right)^{t - \max(s_1, s_2)}\right) \le \binom{m}{2}\frac{d}{N^2}\cdot\frac{t(t+1)(2t+1)}{6}.$$
   The first bound was measured within $20\%$ of exact exhaustive truth at small $N$; the outer bound is non-vacuous in the small-probability window $m^2 d t^3 \ll N^2$ and exhibits the exact $O(m^2 d t^3 / N^2)$ early-time cubic hazard scaling.
3. **Exact Two-Regime & Cubic-Speedup Theorem for `hazardWallTime` (Defined Continuum Model):** Defining the cumulative parallel detection hazard
   $$\Lambda(m, N, \theta, t) := \int_0^t \frac{m^2 s}{N}\big(1 - e^{-\theta(t - s)}\big)\,ds = \frac{m^2}{N}\!\left(\frac{t^2}{2} - \frac{t}{\theta} + \frac{1 - e^{-\theta t}}{\theta^2}\right),$$
   the model expected wall-clock time $\mathrm{hazardWallTime}(m, N, \theta) = \int_0^\infty e^{-\Lambda(m, N, \theta, t)}\,dt$ satisfies the exact scaling law $\mathrm{hazardWallTime}(m, N, \theta) = \frac{1}{\theta}\,\mathrm{dimlessWallTime}(\rho)$ with dimensionless parallelism parameter $\rho := \frac{m}{\theta\sqrt{N}}$, where:
   - **Classical vOW Regime ($\rho \to 0^+$, i.e. $m \ll \theta\sqrt{N}$):** $\mathrm{dimlessWallTime}(\rho) - \frac{\sqrt{\pi/2}}{\rho} \longrightarrow 1$, recovering vOW 1999's exact $\frac{1}{m}\sqrt{\frac{\pi N}{2}} + \frac{1}{\theta}$.
   - **High-Parallelism Cubic Regime ($\rho \to \infty$, i.e. $m \gg \theta\sqrt{N}$):** $(\rho^2/6)^{1/3}\,\mathrm{dimlessWallTime}(\rho) \longrightarrow \Gamma(4/3) \approx 0.8930$, giving wall-clock scaling $\Gamma(4/3)\big(\frac{6N}{\theta m^2}\big)^{1/3} \ll \frac{1}{\theta}$.
   - **Breaking the $+1/\theta$ Floor:** For every $\rho \ge 4$, $\mathrm{dimlessWallTime}(\rho) < 1$ (evaluated numerically as $0.6846$ at $\rho = 4$, leaving a $31\%$ margin), proving that high parallelism beats vOW's supposed $1/\theta$ detection barrier because among many early colliding trail pairs, the earliest pair whose merged suffix happens to hit $D$ quickly triggers detection well before time $1/\theta$.

---

## 4. Milestone M3: Rigorous Finite-$N$ `SFP` Bounds & Exact Continuum Closed Form (Theorems 5–6)

In **Static Fill-$w$-then-Probe (`SFP`)**, each version runs Phase 1 (collecting $w$ independent trails $x_1 : \mathrm{Fin}\,w \to \mathrm{Fin}\,N$ into a zero-overwrite table of exact capacity $w$) followed by Phase 2 (probing $K_2 = (\beta - 1)w$ trails $x_2 : \mathrm{Fin}\,K_2 \to \mathrm{Fin}\,N$ against the frozen table with zero Phase-2 writes).

### Theorem 5 (`VowParallelCollision.finite_N_golden_sfp_rigorous_bounds`)
*First rigorous finite-$N$ $O(N^{3/2}/\sqrt{w})$ proof for DP golden-collision search on uniform `f : Fin N → Fin N`.*

For $1 \le w, K_2$, $8N \le d^2$, $4d \le N$, $6N \le d L$, and distinct non-DP $u, v \notin D$, conditioned on $F_{\mathrm{col}} = \{f : f(u) = f(v)\}$ with $r_1 := wN/(8d^2)$ and $r_2 := K_2 N/(8d^2)$:
1. **Finite-$N$ Lower Bound on $p_{\mathrm{gold}}$:**
   $$p_{\mathrm{gold}} \ge \frac{1}{2048}\left(\frac{d}{N}\right)^2\frac{r_1}{1 + r_1}\cdot\frac{r_2}{1 + r_2}.$$
   *Proof architecture:* Restrict $(|T_u|, |T_v|)$ to the non-empty window $[\lceil N^2/(4d^2)\rceil, \lfloor N^2/(2d^2)\rfloor]$ (total joint mass $\ge \frac{1}{128}(d/N)^2$ via Theorem 2(iii) and elementary Stirling/FTC bounds); prove via Cayley depth tails that at least $1/2$ of all $k^{k-2}$ rooted trees on $k$ vertices have $\ge k/2$ vertices within depth $3\sqrt{k}$; show the downstream walk from $y^* = f(u)$ avoids $T_u \cup T_v$ and hits $D$ within $\lfloor 2N/d\rfloor$ steps with probability $\ge 1/4$ (total trail length $\le 6N/d \le L$); and apply $1 - (1 - p)^n \ge np/(1 + np)$ independently to Phase 1 and Phase 2.
2. **Finite-$N$ Upper Bound on $p_{\mathrm{gold}}$:**
   $$p_{\mathrm{gold}} \le \frac{2 w(w + 2K_2)}{d^2},$$
   accounting for Step-1 DP starts (which contribute a factor $(1 + d/N)^2 \le 25/16 < 2$). *Informative regime:* non-vacuous ($< 1$) whenever $2w(w + 2K_2) < d^2$, which in the corollary regime ($wN \le d^2, K_2 \le 4w$) holds for all $w < N/18$.
3. **Conditional Expected Collect Work Bound:** $\mathrm{expWork} \le (w + K_2)\frac{N}{d}\big(1 + \frac{2L}{d}\big)$.
4. **Sequential $O(N^{3/2}/\sqrt{w})$ Corollary:** Whenever $wN \le d^2 \le 16wN$, $w \le K_2 \le 4w$, and $dL \le 24N$,
   $$\frac{\mathrm{expWork}}{p_{\mathrm{gold}}} \le 10^7\,\frac{N\sqrt{N}}{\sqrt{w}}.$$
   *Scope note:* Theorem 5 proves a sequential expected-work **upper** bound (no internal `/m` parallel factor and no matching constant lower bound; cf. Dinur 2020's polylog-factor lower bound).

### Theorem 6 (`VowParallelCollision.sfp_continuum_closed_form_and_algebraic_optima`)
Define the idealized (no-cutoff, non-DP-start, DP-image) finite-$N$ `SFP` census `sfpFiniteYield N d w K₂` (normalized by $N/(2w)$ to match distinct collisions per memory slot), $\phi(s) := \sqrt{1 + 2s} - 1$,
$$\mathrm{sfpDistYield}(c_1, \beta) := \frac{c_1^2}{2}\Big[2\,\phi(c_1^{-2})\,\phi(\beta c_1^{-2}) - \phi(c_1^{-2})^2\Big], \qquad \mathrm{sfpAlphaCollect}(c_1, \beta) := \frac{\beta / c_1}{2\,\mathrm{sfpDistYield}(c_1, \beta)}.$$
Theorem 6 proves four exact results:
1. **Finite-$N$ Algorithmic Bridge:** For $1 \le d$, $d + 2 \le N$, $N - d \le L$, $1 \le w$, distinct $u, v \notin D$, and $y \in D$, `sfpFiniteYield N d w K₂ ≤ (N/(2w)) · pGoldDP` (where the common $N/(2w)$ factor matches `sfpFiniteYield`'s per-slot normalization and the residual inequality certifies that exact tree inclusion-exclusion lower-bounds `sfpDetects`).
2. **Exact Continuum Closed Form:** Along any sequence with $w_n \to \infty$, $d_n / N_n \to 0$, $d_n / \sqrt{w_n N_n} \to c_1 > 0$, and $(w_n + K_{2,n})/w_n \to \beta \ge 1$ (without requiring $w \gg N^{1/3}$—the 2-D dominated convergence argument controls the $w$-effect and $\theta$-effect separately),
   $$\mathrm{sfpFiniteYield}(N_n, d_n, w_n, K_{2,n}) \longrightarrow \mathrm{sfpDistYield}(c_1, \beta).$$
3. **Exact Algebraic Minimum on the $\beta = 1$ Slice (Pure Fill-$w$):** For all $c_1 > 0$,
   $$\mathrm{sfpAlphaCollect}(c_1, 1) \ge \frac{3\sqrt{6}}{4} \approx 1.837117, \qquad \text{with equality iff } c_1 = \sqrt{\frac{2}{3}}.$$
   *Proof note:* Setting $u = \sqrt{1 + 2/c_1^2} > 1$ reduces the bound to the pure polynomial identity $(u + 1)^3 - 27(u - 1) = (u - 2)^2(u + 7) \ge 0$.
4. **Certified Numeric Anchor at $(1.07, 2.20)$:** $\mathrm{sfpAlphaCollect}(107/100, 220/100) < 15665/10000 = 1.5665$ (proved via 6-digit rational square-root brackets; true value $1.566396133$, margin $1.04 \times 10^{-4}$).
   *Honest optimality boundary (Audit R3-1):* Two-dimensional global optimality of the exact closed form `sfpAlphaCollect` (`1.56639165` at `(1.06838, 2.20557)`) is **not** formalized in Lean—only the exact $\beta = 1$ slice minimum ($3\sqrt{6}/4$) and the point upper bound at the anchor $(1.07, 2.20)$ are machine-checked, while comparison against vOW 1999's published `(2.25, 10)` baseline (`1.9678 ± 0.0010`) and re-optimized `OW` (`1.8826 ± 0.0013`) rests on our continuum Monte-Carlo distinct-collision denominator combined with closed-form collect work (`scripts/vow_theory_check.py`, `M = 1,000,000`, `seed = 202601`).

---

## 5. Milestone M4: Inverse-Gaussian Slot Traffic, `OW > KF` Dominance & Literal vOW Finite-$N$ Proof (Theorems 7–9)

### Theorem 7 (`VowParallelCollision.borel_inverse_gaussian_slot_traffic_and_chi2_tside`)
*Why naive mean-field $R \equiv 1$ fails for direct-mapped vOW even as $N, w \to \infty$.*

In direct-mapped vOW with $\theta = c_1\sqrt{w/N}$, each of the $w$ memory slots receives $M = |D|/w = c_1\sqrt{N/w} = c_1^2 / \theta$ distinct DP basins. Because each DP basin is a critical Galton–Watson tree with offspring $\mathrm{Poisson}(1 - \theta)$ (the classical Borel–Tanner law; Borel 1942, Tanner 1961) modified by Step-1 DP starts, individual basins exhibit a $k^{-3/2}$ power-law tail at scale $1/\theta^2 = N/(c_1^2 w)$—the exact same scale as the total mass $N/w$ entering a slot. Consequently, the Law of Large Numbers **fails**: the normalized slot overwrite traffic $R_s$ does not concentrate around $1$.

Theorem 7 formalizes this complete microscopic theory (crediting Otter–Dwass / Kolchin for classical branching stable-$1/2$ convergence while establishing the new Step-1 DP basin law and vOW slot-traffic application):
1. **Classical Borel$(1-\theta)$ & New Step-1 DP Basin Moments:** For all $0 < \theta < 1$,
   - Classical `borelPMF`: $\sum = 1$, $\mathbb{E}[B] = 1/\theta$, $\mathbb{E}[B^2] = 1/\theta^3$, Lambert-$W$ equation $G_B(z) = z e^{(1-\theta)(G_B(z)-1)}$ on $[0, 1]$.
   - New Step-1 DP basin `step1BasinPMF` (convolving $B - 1$ with $\mathrm{Poisson}(\theta B)$): $\sum = 1$, $\mathbb{E}[S_d] = 1/\theta$, **exact finite-$\theta$ second moment**
     $$\mathbb{E}[S_d^2] = \frac{1 + 2\theta - \theta^2}{\theta^3},$$
     PGF $G_{S_d}(z) = G_B(z e^{\theta(z-1)}) / z$, and universal scaling sandwich $\theta\phi(s) - s\theta^2 \le 1 - G_B(e^{-s\theta^2}) \le \theta\phi(s)$ for all $s \ge 0$.
2. **Non-Concentrating Inverse-Gaussian Slot-Traffic Limit:** Whenever $\theta_n \to 0^+$ and $M_n \theta_n \to c_1^2 > 0$, both $(G_B(e^{-s\theta_n/M_n}))^{M_n}$ and $(G_{S_d}(e^{-s\theta_n/M_n}))^{M_n}$ converge pointwise for all $s \ge 0$ to the exact Laplace transform of $\mathrm{IG}(1, c_1^2)$:
   $$\int_0^\infty \mathrm{igDensity}(c_1, x)\,e^{-sx}\,dx = \exp\!\left(-c_1^2\!\left(\sqrt{1 + \frac{2s}{c_1^2}} - 1\right)\right),$$
   with certified mean $\int_0^\infty x\,\mathrm{igDensity}(c_1, x)\,dx = 1$ and **non-vanishing variance** $\int_0^\infty (x - 1)^2\,\mathrm{igDensity}(c_1, x)\,dx = 1/c_1^2$.
3. **$\chi^2_1$ Downstream Masking-Tree Limit (`tSidePGF`):** Along the path from $y^* = f(u^*) = f(v^*)$ to its DP $d^*$ (geometric length with parameter $\theta$), non-golden side branches hang off every intermediate vertex, producing `tSidePGF θ z := ∑_{m≥0} θ(1-θ)^m (G_B(z)/z)^{m+1}`. For every fixed $s \ge 0$, as $\theta \to 0^+$,
   $$\mathrm{tSidePGF}(\theta, e^{-s\theta^2}) \longrightarrow \frac{1}{\sqrt{1 + 2s}} = \int_0^\infty \frac{e^{-x/2}}{\sqrt{2\pi x}}\,e^{-sx}\,dx,$$
   the exact Laplace transform of $\chi^2_1$.

### Theorem 8 (`VowParallelCollision.overwrite_vs_keepfirst_dominance_and_jensen_amplification`)
Conditioned on normalized arrival rates $\lambda_a, \lambda_b > 0$ for the two golden ancestor branches and $\lambda_o > 0$ for other arrivals hashing into the same slot over dimensionless version horizon $\beta > 0$ ($\Lambda = \lambda_a + \lambda_b + \lambda_o$), consider the 3-state single-slot CTMC (`owCTMC` killed on first $(a, b)$ or $(b, a)$ collision; `owFullCTMC` unkilled) vs. Keep-First (`pHitKF`). Theorem 8 establishes four exact results:
1. **Closed-Form Keep-First Hit Probability:** Exact elementary formula for `pHitKF β la lb lo`.
2. **Exact Leading-Order Total-Collision Equivalence (`totOW = totKF`):** Because $\mathrm{owFullCTMC} + \Lambda I$ is rank-1 ($\mathbf{M}^2 = \Lambda\mathbf{M}$), the marginal slot occupancies match **pointwise in time**, proving
   $$\mathrm{totOW} = \mathrm{totKF} = 2\lambda_a\lambda_b\,\mathrm{totColKernel}(\beta, \Lambda), \qquad \mathrm{totColKernel}(\beta, x) := \frac{1}{x}\!\left(\beta - \frac{1 - e^{-x\beta}}{x}\right).$$
3. **Universal Strict First-Hit Dominance (`pHitKF < pHitOW`):** For **all** $\beta, \lambda_a, \lambda_b, \lambda_o > 0$, `pHitKF β la lb lo < pHitOW β la lb lo` strictly. Neither policy dominates pathwise (e.g., word `a, o, b` collides under `KF` but not `OW`, whereas `o, o, a, b` collides under `OW` but not `KF`), and because leading $O(\lambda_a\lambda_b)$ terms coincide identically, the relative gap drops as low as $8.33 \times 10^{-14}$ on $\text{grid } \{10^{-3}\dots 10^3\}^4$. The Lean proof uses uniformization $e^{\beta Q} = e^{-\Lambda\beta} e^{\beta(Q + \Lambda I)}$ and an exact **gap-exchangeability multiset bijection** over every triple $(n_A, n_B, n_O)$ (with strict inequality witnessed at $(2, 1, 1)$), cleanly explaining why `OW` produces $+25.6\%$ more distinct collisions than `KF` at $(2.25, 10.0)$ (`1.1293 ± 0.0005` vs. `0.8993 ± 0.0006`) from the exact same number of total collisions (`1.3359`).
4. **Strict Convexity & Jensen Amplification under $\mathrm{IG}(1, c_1^2)$ Traffic:** From the integral representation $\mathrm{totColKernel}(\beta, x) = \int_0^\beta (\beta - s)e^{-xs}\,ds$, $r \mapsto \mathrm{totColKernel}(\beta, r + u)$ is strictly convex on $(0, \infty)$ for all $\beta > 0, u \ge 0$, implying strictly
   $$\mathrm{totColKernel}(\beta, 1 + u) < \int_0^\infty \mathrm{totColKernel}(\beta, r + u)\,\mathrm{igDensity}(c_1, r)\,dr.$$
   Hence non-concentrating $\mathrm{IG}(1, c_1^2)$ slot traffic strictly amplifies collision yield above naive $R \equiv 1$ mean-field theory—accounting precisely for the $+7.9\%$ gap between `1.2386 w` (mean field, exact 1-D Fubini quadrature) and `1.3359 w` ($\mathrm{IG}$ continuum, exact 1-D Fubini quadrature; matching vOW 1999's `1.3 w` and true random maps' `1.3269 ± 0.0159 w`).

### Theorem 9 (`VowParallelCollision.finite_N_vow_overwrite_and_poly_trail_equiv`)
1. **First Rigorous Finite-$N$ Proof for Literal Direct-Mapped Always-Overwrite vOW 1999 (RFM Algorithm):** Define `owDetects` literally on a fixed $w$-entry direct-mapped array (`(f^[trailLen] (x₀ j)).val % w`): a pair of trails $i < k$ detects $(u, v)$ iff they collide at $(u, v)$ (or $(v, u)$) and **no** intervening trail $i < j < k$ reaching a DP writes to the same slot `val % w`. For $1 \le w$, $2 \le K$, $8N \le d^2$, $4d \le N$, $6N \le dL$, and distinct $u, v \notin D$, conditioned on $F_{\mathrm{col}} = \{f : f(u) = f(v)\}$:
   $$p_{\mathrm{gold}}^{\mathrm{OW}} \ge \frac{1}{8192}\left(\frac{d}{N}\right)^2\frac{K(K - 1)\big(\frac{N}{8d^2}\big)^2}{\big(1 + K(\frac{2}{w} + \frac{20 N}{d^2})\big)^2}, \qquad \mathrm{expWork} \le K\frac{N}{d}\left(1 + \frac{2L}{d}\right),$$
   and whenever $2 \le w \le K \le 12 w$, $wN \le d^2 \le 16wN$, and $dL \le 24N$,
   $$\frac{\mathrm{expWork}}{p_{\mathrm{gold}}^{\mathrm{OW}}} \le 10^{11}\,\frac{N\sqrt{N}}{\sqrt{w}}.$$
   *Proof architecture:* Extends Theorem 5's ancestor-tree and downstream-path conditioning with a Markov bound on total slot mass (`w ≤ d` symmetry across $D \setminus \{d^*\}$ vs. `w > d` injectivity of `val % w` on $D$, bounding slot mass by $2(N/w + 9N^2/d^2)$ with probability $\ge 1/2$), followed by first-two-hits conditioning on the subset of trails landing in $A \cup B \cup S_{\mathrm{bad}}$.
2. **`polyMap` $q$-Trail Transfer Lemma & Low-Memory Bounded-Independence Frontier:** Transposing `quotient-rho-mixing-lean`'s `gf2_poly_twise_indep_and_qtrail_equiv` to direct iteration of a degree-$< t$ polynomial self-map `polyMap c x = ∑_{j < t} c_j x^j` over any finite field $F$, whenever $q L \le t$, the joint law of $q$ length-$L$ trajectories is **identically equal** to that of a uniform random function $F \to F$.
   *Prose remark on the $w = \Omega(N^{1/3})$ frontier (outside Lean):* Because low-memory DP trails have length $L_{\max} = \Theta(1/\theta) = \Theta(\sqrt{N/w})$, exact 4-trail second-moment equivalence requires $t = \Theta(\sqrt{N/w})$-wise independence, which fits within the $w$-slot memory budget iff $\sqrt{N/w} = O(w)$, i.e. $w = \Omega(N^{1/3})$. Meanwhile, $t = 2$ fails trivially (affine bijections $ax + b$ over $\mathbb{F}_p$ have zero collisions with probability $1 - 1/p$).

---

## 6. Empirical & Numerical Verification Tables (`scripts/` — External to Lean 4)

> **Verification Boundary & Reproducibility Provenance:** Every number in Tables 6.1–6.7 below is directly computed by the committed companion scripts in [`scripts/`](scripts/) (`vow_single_dp_probe.py`, `vow_golden_probe.py`, `vow_theory_check.py`) and recorded in their committed JSON outputs (`scripts/vow_single_dp_results.json`, `scripts/vow_golden_results.json`, `scripts/vow_theory_check_results.json`). Method provenance is separated explicitly: (a) **exact rational enumeration** (`fractions.Fraction`, Table 6.1); (b) **exact closed-form algebra & SymPy** (`SFP` rows in Tables 6.5–6.7, exact $3\sqrt{6}/4$, plus `FIFO` total collisions $(\beta - 1/2)/c_1^2$ and locate work $2(\beta - 1/2)/c_1^3$); (c) **exact 1-D adaptive quadrature** (`scipy.integrate.quad`, `hazardWallTime` in Table 6.3 and the Fubini `tot/w`, locate-work, locate-fraction, and naive mean-field $R \equiv 1$ integrals for `OW`/`KF`); (d) **continuum Monte-Carlo evaluation** (`M = 1,000,000`, `seed = 202601`, with explicit standard errors `± SE`: 4-D for `OW`/`KF` and variable-dimension Poisson-arrival for `FIFO` distinct collisions `dist/w` and `vers·w/N`, combined with closed-form collect and 1-D quadrature / closed-form locate work for hybrid $\alpha_{\mathrm{col}}$, $\alpha_{\mathrm{tot}}$, and $\alpha(0.15)$); and (e) **Monte-Carlo simulation on true uniform random mappings** (Tables 6.2–6.6). None of the floating-point values or Monte-Carlo estimates below is asserted as a Lean 4 theorem.

### Table 6.1 — Exact Rational Brute-Force Checks Over All $N^N$ Maps (`scripts/vow_theory_check.py`, Part 1)

| Identity Verified | Parameter Sets | Total Configurations Exhaustively Checked | Max Exact Rational Error |
|---|---|---:|---:|
| Single non-DP tree law (`singleTreeProb`) | $(N, d) \in \{(5,1),(5,2),(6,2),(6,3)\}$ | $125,\; 25,\; 216,\; 36$ | **`0`** (exact) |
| Joint golden-pair law (`jointTreeProb`) | $(N, d) \in \{(5,1),(6,2),(6,3)\}$ | $25,\; 36,\; 6$ | **`0`** (exact) |
| Deferred-decisions $p_{\mathrm{trap}}(N, d)$ | $N = 5,\; d \in \{1, 2, 3\}$ | $15,625$ `(f, x₀)` pairs each | **`0`** (`9336/15625`, `1071/3125`, `112/625`) |

### Table 6.2 — Non-DP Cycle Trapping Phase Transition (`N = 2^{16}`, 4,000 Independent Fresh Maps per $c$)

| $c = \theta\sqrt{N}$ | Empirical $p_{\mathrm{trap}}$ (4,000 fresh maps) | Exact Continuum Theory | $z$-score | Formal Upper Bound $1/c^2$ |
|---:|---:|---:|---:|---:|
| `0.25` | `0.74375 ± 0.00690` | `0.74054` | `+0.46` | `1.00000` |
| `0.50` | `0.56300 ± 0.00784` | `0.56182` | `+0.15` | `1.00000` |
| `1.00` | `0.34200 ± 0.00750` | `0.34432` | `-0.31` | `1.00000` |
| `2.00` | `0.15350 ± 0.00570` | `0.15726` | `-0.66` | `0.25000` |
| `4.00` | `0.04900 ± 0.00341` | `0.05339` | `-1.29` | `0.06250` |

### Table 6.3 — Single-Collision Low-$c$ Blowup, Cutoff Optimization & High-$m$ Cubic Speedup (`scripts/vow_single_dp_probe.py`)

| Regime | $(N, c, m, c_3, w)$ | Empirical Wall Steps | vOW 1999 ($\frac{1}{m}\sqrt{\frac{\pi N}{2}} + \frac{1}{\theta}$) | `hazardWallTime` Integral | Emp / vOW | Emp / Ours | Mechanism |
|---|---|---:|---:|---:|---:|---:|---|
| Low-$c$ trap | $(2^{16}, 1.0, 1, 20, \infty)$ | `24,678.4 ± 2,536.9` | `576.8` | — | **`42.78×`** | — | `self1st = 59%`, `4.74` aborts × $20/\theta$ |
| Low-$c$ trap | $(2^{16}, 4.0, 1, 20, \infty)$ | `1,001.6 ± 66.4` | `384.8` | — | **`2.60×`** | — | `self1st = 26.5%`, cycle waste |
| Cutoff sweep | $(2^{16}, 8.0, 1, 20, \infty)$ | `498.1 ± 20.9` | `352.8` | — | `1.412` | — | $c_3 = 20$ wastes trapped steps |
| **Opt cutoff** | $(2^{16}, 8.0, 1, \mathbf{5}, \infty)$ | **`404.6 ± 10.0`** | `352.8` | — | **`1.147`** | — | $c_3^* \approx 2\ln 8 \approx 4.2$ saves 19% |
| Parallel | $(2^{18}, 16, 1, 20, \infty)$ | `704.4 ± 20.1` | `673.7` | `672.5` | `1.046` | `1.048` | Classical regime ($m \ll c$) |
| Parallel | $(2^{18}, 16, 4, 20, \infty)$ | `199.1 ± 5.1` | `192.4` | `188.1` | `1.035` | `1.059` | Transition regime |
| **High-$m$** | $(2^{18}, 16, \mathbf{16}, 20, \infty)$ | **`59.5 ± 1.5`** | `72.1` | **`60.5`** | **`0.825`** | **`0.983`** | Breaks $+1/\theta$ floor ($1/\theta = 32$) |
| **High-$m$** | $(2^{18}, 16, \mathbf{64}, 20, \infty)$ | **`22.4 ± 0.5`** | `42.0` | **`21.9`** | **`0.532`** | **`1.021`** | Nearly $2\times$ faster than vOW (cubic `20.6`) |
| Large-$N$ | $(2^{20}, 32, 16, 20, \infty)$ | `100.5 ± 3.8` | `112.2` | **`104.8`** | `0.896` | **`0.960`** | Matches within $1.1\,\mathrm{SE}$ |
| Low-$w$ table | $(2^{18}, 16, 4, 20, \mathbf{8})$ | `368.3 ± 16.4` | `192.4` | — | `1.914` | — | Finite-table overwrite penalty ($w < \text{DPs}$) |

### Table 6.4 — Microscopic Laws on True Uniform Random Maps (`scripts/vow_theory_check.py`, Part 3)

1. **Step-1 DP Basin Second Moment ($N = 2^{18}, w = 256, \theta = 0.07031$, 460,800 DP basins across 25 uniform maps):** Theoretical $\theta^3\mathbb{E}[S_d^2] = 1 + 2\theta - \theta^2 = \mathbf{1.1357}$ vs. measured **`1.1142 ± 0.0222`** (within $0.97\,\mathrm{SE}$).
2. **Inverse-Gaussian Slot Traffic ($N = 2^{18}, w = 256, c_1 = 2.25$, 6,400 hash slots across 25 uniform maps):** Mean `0.99916` (theory `1.00000`), variance `0.21022` (continuum $\mathrm{IG}(1, c_1^2)$ `0.19753`, exact finite-$\theta$ variance $(1+\theta-\theta^2)/c_1^2 = 0.21044$, agreeing to `0.11%`), KS test vs. $\mathrm{IG}(1, c_1^2)$: `stat = 0.0163, p = 0.0653`.
3. **Laplace Transform Validation (Slot Traffic $R_s$ and Downstream Masking Tree $C = \theta^2 |T_{\mathrm{side}}|$, 2,930 samples at $N = 2^{17}, \theta = 0.02$):**

| Laplace Argument $s$ | Emp $\mathbb{E}[e^{-s R_s}]$ | Theory $\mathrm{IG}(1, c_1^2)$ | Diff | Emp $\mathbb{E}[e^{-s C}]$ | Theory $\chi^2_1$: $(1 + 2s)^{-1/2}$ | Diff |
|---:|---:|---:|---:|---:|---:|---:|
| `0.5` | `0.62141` | `0.62034` | `+0.00107` | `0.71127` | `0.70711` | `+0.00416` |
| `1.0` | `0.40188` | `0.39973` | `+0.00215` | `0.57715` | `0.57735` | `-0.00020` |
| `2.0` | `0.18364` | `0.18070` | `+0.00294` | `0.44171` | `0.44721` | `-0.00551` |
| `5.0` | `0.02709` | `0.02548` | `+0.00161` | `0.29181` | `0.30151` | `-0.00970` |

### Table 6.5 — Single-Version Golden-Collision Census vs. Continuum Theory (`scripts/vow_golden_probe.py` Exp A & `scripts/vow_theory_check.py` Part 4B)

Theory `tot/w` is exact (1-D Fubini quadrature for `OW`/`KF`, closed form for `SFP`/`FIFO`); theory `dist/w`, $\alpha_{\mathrm{col}}$, and $\alpha_{\mathrm{tot}}$ are exact closed forms for `SFP` and continuum Monte-Carlo (`M = 1,000,000`, `seed = 202601`, with `± SE`: 4-D for `OW`/`KF`, variable-dimension Poisson-arrival for `FIFO`, combined with exact collect/locate numerators for hybrid work constants).

| Discipline | $(N, w, c_1, \beta)$ | Emp `tot/w` | Theory `tot/w` | Emp `dist/w` | Theory `dist/w` | Rel Diff (`dist/w`) | Emp $\alpha_{\mathrm{col}}$ | Theory $\alpha_{\mathrm{col}}$ | Emp $\alpha_{\mathrm{tot}}$ | Theory $\alpha_{\mathrm{tot}}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`OW` (vOW 99)** | $(2^{22}, 256, 2.25, 10.0)$ | `1.3269 ± .0159` | **`1.3359`** | `1.1196 ± .0117` | **`1.1293 ± .0005`** | **`-0.86%`** | `1.9932` | **`1.9678 ± .0010`** | `2.4662` | **`2.4370 ± .0012`** |
| `OW` (H&G opt) | $(2^{20}, 128, 1.65, 8.5)$ | `1.7137 ± .0201` | `1.7504` | `1.3439 ± .0134` | `1.3678 ± .0009` | `-1.75%` | `1.9908` | `1.8831 ± .0012` | `2.6458` | `2.5402 ± .0017` |
| `KF` (No-OW) | $(2^{20}, 128, 2.25, 10.0)$ | `1.2961 ± .0255` | **`1.3359`** | `0.8711 ± .0141` | **`0.8993 ± .0006`** | `-3.13%` | `2.6078` | `2.4711 ± .0015` | `3.2023` | `3.0603 ± .0019` |
| **`SFP` ($\beta = 1$)** | $(2^{20}, 128, \sqrt{2/3}, 1.0)$ | `0.7181 ± .0268` | **`0.7500`** | `0.3285 ± .0059` | **`0.3333`** *(exact)* | **`-1.46%`** | `2.2807`* | **`1.8371`** *(exact)* | `4.8500` | `4.5928` *(exact)* |
| `SFP` (opt, $w=128$) | $(2^{20}, 128, 1.07, 2.20)$ | `1.4820 ± .0381` | **`1.4848`** | `0.6480 ± .0064` | **`0.6563`** *(exact)* | `-1.26%` | `1.8384`* | **`1.5664`** *(exact)* | `3.9662` | `3.6808` *(exact)* |
| **`SFP` (opt, $w=256$)** | $(2^{22}, 256, 1.07, 2.20)$ | `1.4562 ± .0410` | **`1.4848`** | `0.6500 ± .0064` | **`0.6563`** *(exact)* | **`-0.96%`** | **`1.6447`** | **`1.5664`** *(exact)* | `3.7145` | `3.6808` *(exact)* |
| `SFP` (BT opt) | $(2^{20}, 128, 2.25, 2.85)$ | `0.4547 ± .0115` | `0.4642` | `0.3314 ± .0055` | `0.3370` *(exact)* | `-1.66%` | `1.9801` | `1.8795` *(exact)* | `2.5879` | `2.4917` *(exact)* |
| **`FIFO` (H&G)** | $(2^{22}, 256, 1.25, 5.00)$ | `2.8531 ± .0431` | **`2.8800`** | `1.3215 ± .0088` | **`1.3231 ± .0012`** | **`-0.12%`** | **`1.6149`** | **`1.5116 ± .0014`** | `3.2955` | `3.2529 ± .0031` |
| `FIFO` (BT) | $(2^{20}, 128, 2.50, 8.00)$ | `1.1646 ± .0200` | `1.2000` | `0.8602 ± .0103` | `0.8928 ± .0009` | `-3.65%` | `1.8976` | `1.7921 ± .0017` | `2.4517` | `2.3298 ± .0022` |

*\*At small $w$ with vOW's legacy cutoff $c_3 = 20$, non-DP cycle waste adds $+c_3/(c_1^2 w)$ to collect work ($+23.4\%$ at $w = 128, c_1 = \sqrt{2/3}$; $+13.6\%$ at $w = 128, c_1 = 1.07$), vanishing as $O(\frac{\ln w}{w})$ under $c_3^* = \ln(c_1^2 w)$ and as $w \to \infty$ (already falling from `1.8384` at $w = 128$ to `1.6447` at $w = 256$ in the two `SFP` rows above). All `OW`/`KF`/`FIFO` continuum theory columns in Tables 6.5–6.7 are evaluated with the same `M = 1,000,000`, `seed = 202601` continuum Monte-Carlo samplers (`scripts/vow_theory_check.py`: 4-D for `OW`/`KF`, variable-dimension for `FIFO`), so every shared configuration matches across tables with explicit Monte-Carlo standard errors.*

### Table 6.6 — Full End-to-End Multi-Version Planted Golden-Collision Recovery ($N = 2^{15}, w = 64$, `scripts/vow_golden_probe.py` Exp B)

| Discipline | $(c_1, \beta, c_3)$ | Runs | Emp `vers·w/N` | Theory `vers·w/N` | Emp $\alpha_{\mathrm{col}}$ | Theory $\alpha_{\mathrm{col}}$ | Emp $\alpha_{\mathrm{tot}}$ | Theory $\alpha_{\mathrm{tot}}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `OW` (vOW 99) | $(2.25, 10.0, 20.0)$ | 128 | `0.4570` | `0.4427 ± .0002` | `2.1407 ± 0.1647` | `1.9678 ± .0010` | `2.6616 ± 0.2047` | `2.4370 ± .0012` |
| `OW` (H&G opt) | $(1.65, 8.5, 20.0)$ | 128 | `0.3290` | `0.3655 ± .0002` | `1.8627 ± 0.1750` | `1.8831 ± .0012` | `2.4791 ± 0.2330` | `2.5402 ± .0017` |
| `KF` (No-OW) | $(2.25, 10.0, 20.0)$ | 128 | `0.5722` | `0.5560 ± .0003` | `2.6802 ± 0.2428` | `2.4711 ± .0015` | `3.3333 ± 0.3020` | `3.0603 ± .0019` |
| `SFP` (un-tuned $c_3$) | $(1.07, 2.20, 20.0)$ | 128 | `0.9223` | `0.7618` *(exact)* | `2.3660 ± 0.2145` | `1.5664` *(exact)* | `4.7756 ± 0.4323` | `3.6808` *(exact)* |
| `FIFO` (un-tuned $c_3$) | $(1.25, 5.00, 20.0)$ | 128 | `0.4196` | `0.3779 ± .0004` | `1.9819 ± 0.1811` | `1.5116 ± .0014` | `3.8635 ± 0.3537` | `3.2529 ± .0031` |
| **`FIFO` (BT opt)** | $(2.50, 8.00, 20.0)$ | 128 | `0.5004` | `0.5600 ± .0005` | `1.6705 ± 0.1374` | `1.7921 ± .0017` | **`2.1878 ± 0.1801`** | **`2.3298 ± .0022`** |
| **`SFP` (opt $c_3^*$)** | $(1.07, 2.20, \mathbf{4.5})$ | 160 | **`0.8249`** | **`0.7618`** *(exact)* | **`1.7592 ± 0.1449`** | **`1.5664`** *(exact)* | `3.6379 ± 0.2993` | `3.6808` *(exact)* |
| **`FIFO` (opt $c_3^*$)** | $(1.15, 4.00, \mathbf{5.0})$ | 160 | **`0.4409`** | **`0.4321 ± .0004`** | **`1.5905 ± 0.1244`** | **`1.5030 ± .0013`** | `3.3592 ± 0.2620` | `3.4918 ± .0030` |

### Table 6.7 — Continuum-Limit Optima Across All Four Exact-Memory-$w$ Disciplines (`scripts/vow_theory_check.py`, Part 4C)

`SFP` rows are exact closed-form optima (`Nelder-Mead` on Theorem 6's formula). `OW`, `KF`, and `FIFO` rows use two-stage Monte-Carlo optimization: Stage 1 selects the best grid point under Common Random Numbers (`seed = 101/103/102`), and Stage 2 evaluates each selected point with an independent unbiased sampler (`M = 1,000,000`, `seed = 202601`) to eliminate selection bias. Near each `OW`/`KF`/`FIFO` minimum, neighboring grid points lie within `~0.001–0.002` (flat bowls); in particular, `OW`'s full-backtrack `(2.25, 10.5)` (`2.4368 ± 0.0012`) is indistinguishable from vOW 1999's `(2.25, 10.0)` (`2.4370 ± 0.0012`) within Monte-Carlo noise.

| Memory Discipline (Exact Capacity $w$ Triples) | Collect-Only ($\kappa = 0$) $\alpha_{\mathrm{col}}^*$ | Selected $(c_1^*, \beta^*)$ ($\kappa = 0$) | Gain vs. vOW 99 ref (`1.9678`) / tuned `OW` (`1.8826`) | Full Backtrack ($\kappa = 1$) $\alpha_{\mathrm{tot}}^*$ | Selected $(c_1^*, \beta^*)$ ($\kappa = 1$) | Gain vs. vOW 1999 (`2.4370`) |
|---|---:|---|---:|---:|---|---:|
| **Keep-First (`KF`)** *(4-D MC)* | `2.2358 ± 0.0015` | $(1.55, 4.0)$ | `-13.6%` | `2.8512 ± 0.0013` | $(2.20, 4.5)$ | `-17.0%` |
| **vOW 1999 (`OW`, ref params)** *(4-D MC)* | `1.9678 ± 0.0010` | $(2.25, 10.0)$ | baseline | `2.4370 ± 0.0012` | $(2.25, 10.0)$ | baseline |
| **vOW 1999 (`OW`, re-optimized)** *(4-D MC)* | **`1.8826 ± 0.0013`** | $(1.60, 8.0)$ | **`+4.3%`** | **`2.4368 ± 0.0012`** | $(2.25, 10.5)$ | `within MC noise` |
| **Pure Fill-$w$ (`SFP`, $\beta = 1$)** *(exact)* | **`1.8371`** ($3\sqrt{6}/4$) | $(\sqrt{2/3}, 1.0)$ | **`+6.6%`** | `4.5928` | $(\sqrt{2/3}, 1.0)$ | `-88.5%` |
| **Static Fill-$w$-then-Probe (`SFP`)** *(exact)* | **`1.5664`** | $(1.0684, 2.2056)$ | **`+20.4%`** vs ref / **`+16.8%`** vs tuned `OW` | `2.4917` | $(2.2441, 2.8262)$ | `-2.2%` |
| **FIFO Sliding Window (`FIFO`)** *(var.-dim MC)* | **`1.5022 ± 0.0013`** | $(1.20, 4.0)$ | **`+23.7%`** (see §7.2) | **`2.3296 ± 0.0018`** | $(2.35, 6.0)$ *(grid edge)* | **`+4.4%`** |

---

## 7. Honest Scope Boundaries, Cryptographic Impact, and Modeling Caveats

Five scope boundaries govern the interpretation of our results—corresponding directly to the main points a specialist cryptanalysis or verification referee would audit:

1. **Random-Function Model (RFM/ROM) Scope:** All finite-$N$ algorithmic bounds (Theorems 2, 3, 4(i)–(ii), 5, 6(i), 9(i)) assume a uniform random mapping `f : Fin N → Fin N`, not a concrete block cipher, hash function, or isogeny walk step. Proving even single-walk $O(\sqrt{N})$ collision for a concrete deterministic hash function is a known complexity-theoretic barrier; the entire vOW literature (van Oorschot–Wiener 1999, Schulte-Geers 2000, Galbraith Ch. 14, Beame–Clifford–Machmouchi 2013, Costello et al. 2020, Dinur 2020, Kudinov–Wagner–Wambsgans 2026) operates in the RFM/ROM. Theorem 9(ii) formalizes the exact $qL \le t$ polynomial-map transfer mechanism explaining why $t$-wise independent derandomization fits inside memory $w$ only above the $w = \Omega(N^{1/3})$ threshold.
2. **Bit-for-Bit Memory Accounting (`SFP` Flat Array / PRTL vs. `FIFO` Index Overhead):** Direct-mapped vOW stores $w$ triples `(x₀, d, len)` in a flat array with zero pointers ($\approx 2\log N - \log w$ bits per entry). In `SFP`, Phase 1 fills an identical flat array of $w$ triples, sorts it once between Phase 1 and Phase 2 in $O(w \log w)$ time (negligible relative to $\sqrt{Nw}$ function evaluations whenever $w \ll N/\log^2 N$)—or packs it into a PRTL (Trimoska–Ionica–Dequen, TCHES 2021) using *fewer* bits per triple via prefix compression—and executes Phase 2 via 100% read-only binary/radix lookups with **zero pointer overhead and zero cross-core write locks**. By contrast, `FIFO` requires maintaining both a $w$-entry ring buffer and a dynamic lookup index ($\sim 1.2\text{–}1.5\times$ RAM overhead, costing $\sim \sqrt{1.3} \approx 1.14\times$ in effective $\alpha_{\mathrm{col}}$ at equal total RAM, raising `1.5022 ± 0.0013` to $\approx 1.71$—still ahead of `OW` `1.9678 ± 0.0010`, but behind `SFP` `1.5664`). Accordingly, **`SFP` is the clean equal-slot algorithmic winner** under collect-dominated or low-locate regimes; our 12-thread shared-memory CPU benchmark ([`paper/appendix_cpu_bench.tex`](paper/appendix_cpu_bench.tex), Appendix A) confirms `+14.4%`–`+16.8%` equal-slot DRAM wall-clock savings on SHA-256 and large-$N$ SipHash-2-4 (while noting that fair equal-byte benchmarks require bit-packed `OW` against prefix-packed `SFP`).
3. **Hansel & Gretel Crumb Overhead & Per-Discipline $\kappa$ Asymmetry ($\kappa \in [0, 1]$):** Collect-only constants ($\alpha_{\mathrm{collect}}$) reflect ideal zero-cost collision locating ($\kappa = 0$). Under an idealized shared residual locate factor $\alpha(\kappa) = \alpha_{\mathrm{collect}} + \kappa\,\alpha_{\mathrm{locate}}$ (`scripts/vow_theory_check.py`, Part 4D; `M = 1,000,000`, `seed = 202601` for `OW`, exact closed form for `SFP`), across the low-locate band $\kappa \in [0.05, 0.25]$, at $\kappa = 0.15$ `SFP` at $(1.25, 2.3)$ ($\alpha(0.15) = 1.8169$) beats `OW` at $(1.80, 8.5)$ ($\alpha(0.15) = 1.9816 \pm 0.0012$) by **`8.3%`**; freely optimizing both disciplines at $\kappa = 0.15$ gives exact `SFP` $\alpha(0.15) = 1.7992$ at $(1.4325, 2.3814)$ vs. `OW` $\alpha(0.15) = 1.9801 \pm 0.0013$ at $(1.70, 8.5)$, a **`9.1%`** reduction. Crucially, however, our 12-thread CPU benchmark ([`paper/appendix_cpu_bench.tex`](paper/appendix_cpu_bench.tex), Appendix A) shows that **zero-table-RAM per-core** 64-crumb Hansel & Gretel (Costello et al., PKC 2020, `ePrint 2019/298`; caching $O(\log(1/\theta))$ private crumbs only along the live trail while re-walking the stored trail from $x_0'$) does **not** share a single $\kappa$: at $N = 2^{30}, w = 2^{20}$ (SHA-256), we measure $\kappa_{\mathrm{OW}} = 0.57$, $\kappa_{\mathrm{PRTL}} = 0.66$, and $\kappa_{\mathrm{SFP}} = 0.85$ because `SFP`'s Phase-1$\times$Phase-1 collisions lack live crumbs on *either* trail, putting `SFP` `4.6%` behind `OW` (`-2.3%` in $\alpha_{\mathrm{tot}}$) while 6-way `PRTL` leads by `+5.9%` (`+2.7%` under full backtracking). Reaching the $\kappa \in [0.05, 0.25]$ low-locate regime therefore requires either table-stored crumbs (counted in the RAM budget) or a setting where locate cost is subdominant.
4. **Small-$w$ Cutoff Fragility & Optimal Cutoff Law ($c_3^* = \ln(c_1^2 w)$):** Because `SFP`'s optimal $c_1 \approx 1.07$ is smaller than `OW`'s $2.25$, keeping vOW's legacy cutoff $c_3 = 20$ inflates small-$w$ `SFP` collect work by $+c_3/(c_1^2 w)$ ($+27.3\%$ at $w = 64$, Table 6.6). Applying the optimal cutoff $c_3^* = \ln(c_1^2 w)$ ($c_3^* = \ln(1.07^2 \times 64) \approx 4.29$ at $w = 64$; simulations run at $c_3 = 4.5$) substantially eliminates this waste at $w = 64$ (`2.3660 ± 0.2145 → 1.7592 ± 0.1449`, within $1.33\,\mathrm{SE}$ of continuum `1.5664`, cutting collect work by `25.6%` relative to un-tuned `SFP` and `17.8%` below `OW (2.25, 10)`'s `2.1407 ± 0.1647`), and at cryptographic memory ($w \ge 2^{20}$) the finite-$w$ cutoff penalty $\ln(c_1^2 w)/(c_1^2 w) < 1.5 \times 10^{-5}$ is completely negligible.
5. **Exact Formal-vs-Numerical Separation & Unformalized Boundaries:**
   - **Finite-$N$ literal `OW` vs. 4-D continuum Monte-Carlo constant (`2.4370 ± 0.0012`):** Theorem 9(i) proves an explicit finite-$N$ sequential $O(N^{3/2}/\sqrt{w})$ upper bound (`10^{11}`) for literal `val % w` direct-mapped `OW` vOW 1999, while Theorems 7–8 formalize its exact microscopic laws ($\mathrm{IG}(1, c_1^2)$, $\chi^2_1$, 3-state CTMC, strict `OW > KF` dominance, strict Jensen amplification). Proving finite-$N$ convergence of literal `OW` all the way to the 4-D continuum Monte-Carlo constant `2.4370 ± 0.0012` is deliberately outside Lean and checked numerically in `scripts/`.
   - **Sequential work vs. parallel `/m` wall-clock scaling:** Theorems 5 and 9(i) bound sequential expected work per golden collision (`expWork / pGold`) without an internal `/m` factor; translating total work to parallel wall-clock time $T_{\mathrm{wall}} = W/m$ requires assuming negligible inter-core synchronization overhead (which `SFP`'s read-only Phase 2 directly favors).
   - **Theorem 6 optimality scope (Audit R3-1):** Theorem 6(iii) proves exact global optimality ($3\sqrt{6}/4$) on the $\beta = 1$ slice only, and Theorem 6(iv) certifies a point upper bound at $(1.07, 2.20)$ (`< 1.5665`); 2-D optimality of the exact closed form (`1.566392` at `(1.0684, 2.2056)`) and comparisons against vOW's 4-D continuum Monte-Carlo baseline `1.9678 ± 0.0010` are numerical, not machine-checked.
   - **Additional non-formalized remarks & informative corners:** Theorem 3's `N/d²` sharpness ($\mathrm{ratio} \to 1^-$) is numerical; Theorem 4(ii)'s union bound is informative for $m^2 d t^3 \ll N^2$; Theorem 5(b)'s upper bound is informative for $2w(w + 2K_2) < d^2$ ($w < N/18$ in the corollary regime); and `k^(k-2)` uses Lean's `ℕ`-subtraction convention $1^{1-2} = 1$ at $k = 1$.

**Concrete Cryptographic Impact (Zero Hype):**
- **Generic claw-finding / MITM / isogeny path-finding / double encryption (`vOW4SIKE`, Delfs–Galbraith, CSIDH, 2AES):** Re-optimizing standard `OW` for Hansel & Gretel from $(2.25, 10) \to (1.60, 8.0)$ saves $4.3\%$ collect work (`1.9678 ± 0.0010 → 1.8826 ± 0.0013`) without modifying the algorithm; switching to `SFP` achieves `1.5664` collect-only (exact closed form), saving $20.4\%$ ($\approx 0.33$ bits) below vOW 1999's published $(2.25, 10)$ and $16.8\%$ ($\approx 0.27$ bits) below re-optimized `OW` with read-only Phase-2 lookups (`+14.4%`–`+16.8%` confirmed wall-clock in our 12-thread DRAM CPU benchmark, and `8.3%–9.1%` at shared $\kappa = 0.15$; under zero-table-RAM per-core H&G crumbs, `SFP`'s Phase-1$\times$Phase-1 pairs raise $\kappa_{\mathrm{SFP}} = 0.85$ vs. $\kappa_{\mathrm{OW}} = 0.57$, where 6-way `PRTL` leads by `+5.9%`); optimal cutoff $c_3^* = \ln(c_1^2 w)$ removes small-$w$ cycle waste.
- **Massive-parallel low-RAM single-collision search (ECDLP, plain hash collisions):** Refutes vOW's $+1/\theta$ wall-clock floor when $m \gg \theta\sqrt{N}$ (nearly $2\times$ faster at $m = 4\theta\sqrt{N}$) and puts RAM-bounded parallel collision search on rigorous foundations.
- **Non-impact boundary:** These constant-factor and foundational results do **not** break any 128-bit primitive and do **not** alter the concrete security of tweaked multi-target hash-based signatures such as SLH-DSA-128s (127 bits; Kudinov–Wagner–Wambsgans `ePrint 2026/2626`) or `leanSig`.

---

## 8. Formalization Architecture, Methodology & Verification

- **Specification Hygiene:** [`Challenge.lean`](Challenge.lean) is 295 lines (25,303 bytes, SHA-256 `bbfb029bf756ba609b6ab2e6a4adc0aed6fa1efe00075cb6eefef1e23f8e12e8`), starts with `module`, uses 7 Mathlib-only `public import`s, and introduces zero custom `structure`, `inductive`, or `class` types. All 38 helper definitions are mirrored verbatim in [`VowParallelCollision/Defs.lean`](VowParallelCollision/Defs.lean) inside `@[expose] public section`, and [`Solution.lean`](Solution.lean) publicly exports all nine proved theorems from `M1_CayleyForestAndSymmetry`, `M2_SingleDPAndCubicRegime`, `M3_GoldenSFPBoundsAndOptima`, and `M4_InverseGaussianAndLiteralVOW` across 23 Lean modules total (21 `VowParallelCollision` modules plus `Challenge` and `Solution`).
- **Methodology & Verification:** Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases. All nine theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry` across all 22 proof and export modules (while the statement-only specification `Challenge.lean` holds the 9 signatures with `sorry` and `warn.sorry = false` scoped solely to `Challenge`), zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Local paranoid multi-kernel `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` passes across all six kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`: `Your solution is okay!`) for all nine theorems against `Challenge.lean` (separate from Palomar Registry's recorded sandboxed verification).

---

## References

- P. Flajolet and A. M. Odlyzko, *Random Mapping Statistics*, Advances in Cryptology — EUROCRYPT '89, LNCS **434**, pp. 329–354 (1990). `doi:10.1007/3-540-46885-4_34`
- P. C. van Oorschot and M. J. Wiener, *Parallel Collision Search with Cryptanalytic Applications*, Journal of Cryptology **12**(1), 1–28 (1999). `doi:10.1007/PL00003816`
- E. Schulte-Geers, *Collision Search in a Random Mapping: Some Asymptotic Results*, 4th Workshop on Elliptic Curve Cryptography (ECC 2000), Essen, invited talk slides (2000).
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, Chapter 14 (2012). `doi:10.1017/CBO9781139012843`
- P. Beame, R. Clifford, and W. Machmouchi, *Element Distinctness, Frequency Moments, and Sliding Windows*, 54th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2013), pp. 290–299; `arXiv:1309.3690` (2013). `doi:10.1109/FOCS.2013.39`
- C. Costello, P. Longa, M. Naehrig, J. Renes, and F. Virdia, *Improved Classical Cryptanalysis of SIKE in Practice*, PKC 2020, LNCS **12111**, pp. 505–534; IACR ePrint 2019/298 (2020). `doi:10.1007/978-3-030-45388-6_18`
- I. Dinur, *Tight Time-Space Lower Bounds for Finding Multiple Collision Pairs and Their Applications*, Advances in Cryptology — EUROCRYPT 2020, LNCS **12105**, pp. 405–434 (2020). `doi:10.1007/978-3-030-45721-1_15`
- M. Trimoska, S. Ionica, and G. Dequen, *Time-Memory Analysis of Parallel Collision Search Algorithms*, IACR Transactions on Cryptographic Hardware and Embedded Systems (TCHES) **2021**(2), 254–274; IACR ePrint 2017/581 (2021). `doi:10.46586/tches.v2021.i2.254-274`
- M. Kudinov, B. Wagner, and E. Wambsgans, *The Exact Bit Security of Hash-Based Signatures*, IACR Cryptology ePrint Archive 2026/2626 (2026). `https://eprint.iacr.org/2026/2626`
- É. Borel, *Sur l'emploi du théorème de Bernoulli pour faciliter le calcul d'une infinité de coefficients. Application au problème de l'attente à un guichet*, C. R. Acad. Sci. Paris **214**, 452–456 (1942).
- J. C. Tanner, *A Derivation of the Borel Distribution*, Biometrika **48**(1–2), 222–224 (1961). `doi:10.1093/biomet/48.1-2.222`
- A. Cayley, *A Theorem on Trees*, Quarterly Journal of Pure and Applied Mathematics **23**, 376–378 (1889).
- A. Rényi, *Some Remarks on the Theory of Trees*, Publications of the Mathematical Institute of the Hungarian Academy of Sciences **4**, 73–85 (1959).
