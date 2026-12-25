VERDICT: NEEDS_FIX

# Final Independent Cold Audit — `vow-parallel-collision-lean`

**Auditor role:** Independent Palomar Registry & *Journal of Cryptology* / CRYPTO reviewer
**Audit date:** 2026-12-24
**Commit audited:** `11dc541` (clean tree, branch `main`)
**Scope:** Every file in the repository, plus `runs/2026-12-24-flagship3/FROZEN_SPEC.sha256` and all gate logs.

---

## 0. Executive Summary

**The Lean 4 artifact is flawless and registry-ready. The documentation's *empirical* half is not.**

All mechanical gates (1, 2) and all Palomar v0.4 / voice-guide compliance checks (4) pass cleanly and were
**independently reproduced from scratch during this audit** — not merely read off prior gate logs. The
nine frozen theorems are genuinely machine-checked, with an axiom footprint of exactly
`[propext, Classical.choice, Quot.sound]` confirmed by six independent kernels.

The Lean-to-prose fidelity of the **machine-checked** claims (Gate 3, formal half) is excellent: I checked
all nine theorem signatures conjunct-by-conjunct against `README.md`, `PAPER.md`, and
`formalization.yaml`, including every hypothesis, every explicit constant (`1/2048`, `1/8192`, `10^7`,
`10^11`, `2w(w+2K₂)/d²`), and every limit. I found **zero** discrepancies, and independently re-derived
several of the underlying mathematical facts to confirm the statements are not merely consistent but
*correct*.

The verdict is `NEEDS_FIX` because of **Gate 3's empirical half**. Three material defects affect public
files:

1. The OW/KF/FIFO continuum constants are described throughout as **"4-D continuum quadrature"** /
   `"numerical quadrature (scipy.integrate)"`. They are **Monte-Carlo estimates**. There is no 4-D
   quadrature anywhere in `scripts/`.
2. `PAPER.md:194` asserts *"Every number in Tables 6.1–6.7 below is produced by the reproducible
   companion scripts."* Several headline numbers are **hardcoded string literals** or have **no code path
   at all**.
3. One quantitative claim is **simply wrong**: the κ = 0.15 crumb comparison is stated as **">13%"** in
   both `README.md:74` and `PAPER.md:288`; the correct figure, computed with the repository's *own*
   estimator, is **8.4%**.

None of these touch `Challenge.lean`, `Solution.lean`, or any Lean proof. **All required fixes are
documentation-only, so the SHA-256 freeze is preserved and no re-proving is needed.**

---

## 1. Gate 1 — Frozen `Challenge.lean` Integrity · **PASS**

| Check | Requirement | Measured | Result |
|---|---|---|---|
| SHA-256 | `bbfb029b…3f8e12e8` | `bbfb029bf756ba609b6ab2e6a4adc0aed6fa1efe00075cb6eefef1e23f8e12e8` | ✅ **unchanged** |
| Line count | `< 300` | **295** | ✅ (5 lines of headroom) |
| Byte count | `< 32,768` | **25,303** | ✅ (7,465 bytes of headroom) |
| Imports | Mathlib-only | 7 × `public import Mathlib.*` | ✅ |
| Custom types | 0 `structure`/`inductive`/`class` | **0** | ✅ |
| File permissions | locked | `-r--r--r--` (chmod 444) | ✅ |

The 7 imports are `Analysis.Convex.Function`, `Analysis.Normed.Algebra.MatrixExponential`,
`Analysis.SpecialFunctions.Gamma.Basic`, `Analysis.SpecialFunctions.Log.Basic`,
`Analysis.SpecialFunctions.Pow.Real`, `Data.Fintype.Perm`, `MeasureTheory.Integral.IntervalIntegral.Basic`.
All resolve to upstream Mathlib `v4.35.0`; none is a local or vendored module.

The file declares **38 definitions and exactly 9 theorems**, each closed by `sorry` — the correct Palomar
Challenge/Solution architecture. It contains no `axiom`, `admit`, or `native_decide` tokens.

### 1.1 Definition-mirror integrity (independently verified)

`PAPER.md:305` claims *"All 38 helper definitions are mirrored verbatim in `VowParallelCollision/Defs.lean`."*
I parsed both files and performed a whitespace-normalized body-by-body comparison:

```
Challenge defs: 38   Defs defs: 38
Total differing/missing: 0
```

The claim is **exactly true** — all 38 definitions are character-identical modulo whitespace, with
identical names. This is the single most important structural check in a Challenge/Solution split (a
silently weakened definition in `Defs.lean` would let a Solution prove something strictly easier than the
frozen spec), and it is clean.

---

## 2. Gate 2 — Mechanical Verification · **PASS**

All results below were produced **during this audit**, pinned to `taskset -c 0-7`, not copied from prior logs.

### 2.1 `taskset -c 0-7 lake build --wfail`

```
Build completed successfully (2911 jobs).
BUILD_EXIT=0
```

**0 errors, 0 warnings.** The log contains only `info:`-level `ring`/`ring_nf` suggestion diagnostics
(5 occurrences in `M4/BorelAndIGTraffic.lean` and `M4/OverwriteCTMC.lean`). These are Lean's
suggestion mechanism firing inside tactic combinators; they are informational, do not trip `--wfail`, and
carry no soundness weight.

### 2.2 Six-kernel paranoid Comparator

```
Lean paranoid kernel accepts the solution
lean4lean kernel accepts the solution        (checked 51883 declarations)
nanoda kernel accepts the solution
con-leche kernel accepts the solution        (accepted 51886 declarations --verified)
con-ron kernel accepts the solution          (accepted 51886 declarations --verified)
Lean default kernel accepts the solution
Your solution is okay!
COMPARATOR_EXIT=0
```

All **6 of 6** kernels accept all **9 of 9** compared declarations against the frozen `Challenge.lean`.

> **Sandbox note (disclosed, not a defect).** `lake comparator --paranoid` alone aborts on this machine:
> `bwrap` is not installed and unprivileged user namespaces are unavailable. The run therefore used
> `--inadvisably-no-sandbox`, exactly as the project's own gate script does. The repository is **honest
> about this** — `README.md:113`, `formalization.yaml:473–478`, and `PAPER.md:306` all print the flag
> verbatim and all state that this is local verification *"separate from Palomar Registry's recorded
> sandboxed verification."* The sandbox protects the *host* from the checked code; it does not affect
> kernel soundness, and six independent kernel implementations agreeing is strong evidence regardless.
> See finding **N1** for a small presentational improvement.

### 2.3 Axiom footprint — independently re-derived via `#print axioms`

All nine declarations report **exactly** `[propext, Classical.choice, Quot.sound]`:

| # | Declaration | Axioms |
|---:|---|---|
| 1 | `cayley_forest_and_abel_identities` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `dp_ancestor_tree_exact_laws_and_symmetry` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `non_dp_cycle_trapping_exact_and_phase_transition` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `parallel_single_dp_hazard_and_cubic_regime` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `finite_N_golden_sfp_rigorous_bounds` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `sfp_continuum_closed_form_and_algebraic_optima` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `borel_inverse_gaussian_slot_traffic_and_chi2_tside` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `overwrite_vs_keepfirst_dominance_and_jensen_amplification` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `finite_N_vow_overwrite_and_poly_trail_equiv` | `[propext, Classical.choice, Quot.sound]` |

No `Lean.ofReduceBool`, no `Lean.trustCompiler`, no custom axiom. **Strictly the three standard axioms.**

### 2.4 Forbidden tokens outside `Challenge.lean`

Scanned `Solution.lean` + all 21 `VowParallelCollision/**` modules for `sorry`, `admit`, `axiom`,
`native_decide`, **including inside comments**:

- **One** substring hit: `M3/GoldenSFPLowerBound.lean:1423` — the English word **"admitting"** in the
  prose comment *"maps admitting shallow disjoint trees…"*. Not a tactic. **Benign.**
- **Zero** genuine occurrences of any forbidden token. ✅

`lakefile.toml` scopes `warn.sorry = false` **solely** to the `Challenge` library; both
`VowParallelCollision` and `Solution` keep `warn.sorry = true`, so `--wfail` would reject any placeholder
in a proof module. This is the correct configuration and is documented accurately at `README.md:116`.

### 2.5 Adversarial scan for kernel bypass (beyond the required checks)

Because a determined author could pass every token check and still weaken verification, I scanned for
elaborator and kernel escape hatches:

- `skipKernelTC`, `debug.*`, `unsafe`, `implementedBy`, `extern`, `opaque`, `partial def`,
  `trustCompiler`, `#exit`, `macro_rules`, `elab`, `syntax` → **none present**.
- Only two `set_option`s exist, both scoped to a single declaration with `… in`:
  - `M4/LiteralVOWOverwrite.lean:786` — `maxHeartbeats 800000` (elaboration time budget; harmless).
  - `M4/OverwriteCTMC.lean:112` — `backward.isDefEq.respectTransparency false` (elaboration-time
    defeq compatibility flag; affects elaboration only, **not** kernel type-checking).
- `decide` is used 8 times, `norm_num` 187 times; **`native_decide` 0 times**. `decide` proofs are
  re-evaluated by the kernel and were accepted by all six kernels independently.

**Nothing can hide behind these options:** every proof term was re-checked end-to-end by six separate
kernel implementations.

---

## 3. Gate 3 — Statement-vs-Prose Fidelity

### 3.1 Machine-checked claims · **PASS (zero discrepancies)**

I compared each of the nine Lean signatures, conjunct by conjunct and hypothesis by hypothesis, against
`README.md` (§"Nine Machine-Checked Theorems" table + §"Core Contributions"), `PAPER.md` §§2–5, and
`formalization.yaml` (`project.description`, `status.scope`, `sources[0].note`, `fidelity.divergences`).

Representative confirmations (all verified against `Challenge.lean` line numbers):

| Claim | Lean source | Verdict |
|---|---|---|
| Thm 5 lower bound `(1/2048)(d/N)²·r₁/(1+r₁)·r₂/(1+r₂)` | L200 | ✅ exact |
| Thm 5 upper bound `2w(w+2K₂)/d²` | L201 | ✅ exact |
| Thm 5 work `(w+K₂)(N/d)(1+2L/d)` | L202 | ✅ exact |
| Thm 5 corollary `≤ 10⁷·N√N/√w` under `wN≤d²≤16wN, w≤K₂≤4w, dL≤24N` | L203–204 | ✅ exact, hypotheses match |
| Thm 9(i) lower bound `(1/8192)(d/N)²·K(K−1)(N/8d²)²/(1+K(2/w+20N/d²))²` | L284–286 | ✅ exact |
| Thm 9(i) corollary `≤ 10¹¹·N√N/√w` under `2≤w≤K≤12w, wN≤d²≤16wN, dL≤24N` | L288–289 | ✅ exact, hypotheses match |
| Thm 2(iv) symmetry `E[½ΣΣdet] = ((N−1)/2)·E[det|Fcol]` | L150–151 | ✅ exact (the `2/(N−1)` framing is correct) |
| Thm 3(ii) ceiling `pTrapFormula N d ≤ N/d²` under `1≤d≤N` | L158 | ✅ exact |
| Thm 4 cubic `(ρ²/6)^{1/3}·dimlessWallTime ρ → Γ(4/3)` | L183 | ✅ exact |
| Thm 4 floor-breaking `∀ρ≥4, dimlessWallTime ρ < 1` | L184 | ✅ exact |
| Thm 6(iii) `sfpAlphaCollect c₁ 1 ≥ 3√6/4`, equality **iff** `c₁=√(2/3)` | L225 | ✅ exact |
| Thm 6(iv) `sfpAlphaCollect (107/100) (220/100) < 15665/10000` | L226 | ✅ exact |

**Scaling-law cross-check.** The headline prose claims are *derived* quantities, so I re-derived them:
combining `hazardWallTime m N θ = (1/θ)·dimlessWallTime(m/(θ√N))` (L181) with L182 gives
`√(πN/2)/m + 1/θ`; with L183 it gives `Γ(4/3)(6N/(θm²))^{1/3}`. **Both match the prose exactly.**

**Mathematical correctness (not just consistency).** A statement can match its prose and still be false. I
independently verified the Lean statements by direct computation:

- Abel binomial identity (Thm 1-iii): exhaustively confirmed for `m < 9`, `x, y < 6` — **OK**.
- Single-tree normalization (Thm 1-iv): confirmed for all `N < 14`, `1 ≤ d < N` — **OK**.
- Joint golden-pair normalization (Thm 1-v): confirmed for all `N < 13` — **OK**.
  (These two confirm `singleTreeProb` and `jointTreeProb` are genuine probability distributions.)
- `pTrapFormula` (Thm 3-i) evaluated from the Lean definition in exact rationals reproduces
  **`9336/15625`, `1071/3125`, `112/625`** — matching `PAPER.md` Table 6.1 **exactly**.
- The `N/d²` ceiling (Thm 3-ii) holds for **all** `N < 60`, `1 ≤ d ≤ N` — no counterexample.
- `PAPER.md:145`'s proof note: `(u+1)³ − 27(u−1) = u³+3u²−24u+28 = (u−2)²(u+7)` — **identity confirmed**.
- `PAPER.md:174`'s rank-1 claim: `owFullCTMC + ΛI` has rows `(lo,lo,lo)`, `(la,la,la)`, `(lb,lb,lb)`,
  hence equals `[lo;la;lb]·[1,1,1]`, so `M² = ΛM` — **confirmed**.
- `3√6/4 = 1.8371173` and `sfpAlphaCollect(1.07, 2.20) = 1.56639613` — **confirmed**, and the stated
  `4.5×10⁻⁶` gap to the 2-D optimum `1.56639165` is accurate.

**Scope-boundary separation.** `PAPER.md:46–51`'s four-layer table (A: finite-`N` RFM algorithm,
B: defined continuum/branching/CTMC models, C: classical combinatorics + transposed lemma,
D: outside-Lean numerics) is **accurate and assigns every conjunct correctly**. The `README.md` table's
"Scope Type" column agrees. Theorem 1 is honestly labeled classical and *not* claimed as new; Theorem 9(ii)
is honestly disclosed as a transposition from `quotient-rho-mixing-lean`, with the shared `unifProb` /
`polyMap` lineage stated in `PAPER.md:53`, `formalization.yaml:305–317`, and the `Challenge.lean` header.
The five scope boundaries are stated in `README.md:72–79` and `PAPER.md:284–294`, with a complementary
"Not formalized" list in `formalization.yaml:357–374` and six `fidelity.divergences` entries. This is
materially more transparent than the required five.

**Conclusion for the formal half: no overclaiming detected.** The large constants (`10⁷`, `10¹¹`) are
printed explicitly everywhere the `O(N^{3/2}/√w)` claim appears, the "first rigorous" novelty claim is
correctly scoped against Beame–Clifford–Machmouchi (whose bound uses *a different algorithm that abandons
DP walks* — stated precisely at `PAPER.md:35`), and the ratio quantity `expWork / pGold` is always written
as a ratio, never as `E[work until success]`.

### 3.2 Empirical / numerical claims · **FAIL**

The defects below were found by reading `scripts/` and re-running the repository's own code. They are
confirmed by my own direct inspection, not accepted on report.

---

#### **F1 — MAJOR: "4-D continuum quadrature" is a misnomer; the method is Monte-Carlo**

`scripts/vow_theory_check.py:391`, `theory_vow_exact(mode, c1, beta, M=120000, seed=777)`, is a
**Monte-Carlo sampler**, not a quadrature routine. Its body draws `rng.standard_normal(M)**2` for the
χ²₁ components, `invgauss.rvs(...)` for the slot traffic `R`, and returns `np.mean(...)` of the integrand.
I confirmed this by direct inspection of the source.

The **only** `scipy.integrate.quad` call in the entire repository is at `vow_theory_check.py:505` — an
unrelated **one-dimensional** hazard survival integral. There is no `dblquad`, `tplquad`, or `nquad`
anywhere.

Consequently every OW/KF/FIFO "theory" constant carries Monte-Carlo sampling error (≈ ±0.003 on α at
`M = 10⁵`) and is **not deterministically reproducible** in the way "adaptive quadrature" implies.

Affected public text:

| File:line | Text |
|---|---|
| `README.md:43` | "evaluate the 4-D continuum quadrature for `OW` and `KF`" |
| `README.md:61` | "`1.1290` *(quadrature)* / `1.1277` *(grid)*" |
| `README.md:101` | "`vow_theory_check.py` — Exact rational brute force & 4-D quadrature" |
| `PAPER.md:51` | "(D) Companion Numerical Quadrature …, 4-D continuum quadrature" |
| `PAPER.md:194` | "numerical quadrature (`scipy.integrate`)" |
| `PAPER.md:255` | "high-order adaptive quadrature" |
| `formalization.yaml:93, 362, 499, 508` | "4-D … quadrature constants", "4-D quadrature baseline" |

> **Important nuance that limits the blast radius.** `theory_vow_exact`'s **`SFP` branch is a genuine
> closed form** (no sampling at all — see `vow_theory_check.py:394–400`). Therefore **every SFP number is
> exact and fully reproducible**: `1.5664`, `1.8371` (`3√6/4`, computed symbolically via SymPy at
> `vow_theory_check.py:161–172`), `4.5928`, `2.4917`, and the 2-D optimum `1.566392` at `(1.0684, 2.2056)`
> all verify to 8 significant figures. The mislabeling affects the **OW / KF / FIFO** constants only.

**Fix:** replace "4-D continuum quadrature" / "high-order adaptive quadrature" with "4-D continuum
Monte-Carlo evaluation (M samples, fixed seed)" in all seven locations; state the sample count and seed;
and attach a sampling uncertainty to each OW/KF/FIFO constant. Keep "closed form" for the SFP family —
that wording is currently *understated*, not overstated.

---

#### **F2 — MAJOR: `PAPER.md:194`'s reproducibility guarantee is not met**

> *"Every number in Tables 6.1–6.7 below is produced by the reproducible companion scripts in `scripts/`."*

This is false for several headline numbers:

1. **`1.9683` and `2.4374` are hardcoded string literals.** `vow_theory_check.py:572` reads:
   ```python
   print(f"  OW   (vOW 1999 ref 2.25, 10.0): alpha_col = 1.9683, alpha_tot = 2.4374")
   ```
   An f-string with **no interpolation** — no code computes these. I confirmed this by reading the line.
   This matters disproportionately: **these two numbers are the baseline against which every headline
   "gain" is quoted** (`+20.4%`, `+24.0%`, `+4.5%`, `+6.7%`, `−14.5%`, …) in `README.md:49–54`,
   `PAPER.md:273–278`, and `PAPER.md:297`.
   *They are, however, accurate* — a high-sample reference run gives `α_col = 1.96810 ± 0.00027` and
   `α_tot = 2.43739 ± 0.00035`. The problem is provenance, not correctness. Note the script's own default
   invocation at `(2.25, 10.0)` returns `1.9713 / 2.4417`, which does **not** round to the printed pair.
2. **`0.4429` (versions) and `19.25%` (locate fraction)** have no code path; they are hand-derived from the
   hardcoded pair (`1/(2×1.1290)` and `1 − 1.9683/2.4374` respectively). The arithmetic is right, but
   `README.md:62–63` presents them as script outputs.
3. **`1.2381` (naive mean-field, `README.md:60`)** has no mean-field code path in any script.
4. **`1.1317` (measured Step-1 basin second moment, `PAPER.md:231`)** is not computed by
   `verify_microscopic_laws`, which emits mean/variance/KS/Laplace values only.
5. **Two `PAPER.md` Table 6.6 rows cannot be regenerated**: the `SFP (opt c₃*)` row (`c₃ = 4.5`, 160 runs)
   and the `FIFO (opt c₃*)` row (`c₃ = 5.0`, 160 runs). `run_exp_b` (`vow_golden_probe.py:420–427`) ships
   only `c₃ = 20`, 128 runs. `git log` shows `scripts/` was committed once and never amended, so the
   configuration that produced these two rows is not in the repository.
6. **`cross_check_all` (`vow_theory_check.py:485–539`) is gated** on `vow_single_dp_results.json` and
   `vow_golden_results.json`, neither of which is committed. On a fresh clone, Parts 4A/4B silently
   produce nothing — taking with them the theory columns of Tables 6.3/6.5 and the KF entries of Table 6.7.

> **Credit where due:** the Monte-Carlo rows I *could* re-run reproduced **bit-for-bit**: the
> `N = 2²², w = 256` census (`1.3269 ± 0.0159`, `1.1196 ± 0.0117`, `19.18%`, `2.4662`) in 1.3 s, and the
> `N = 2¹⁵, w = 64` end-to-end row (`0.4570`, `2.1407 ± 0.1647`, `2.6616 ± 0.2047`) in 47 s. The
> simulation harness is sound and seed-stable; the gap is in committed configuration and provenance.

**Fix:** compute `1.9683`/`2.4374` in code (or label them as a pinned reference with the sample count and
seed that produced them); commit the two missing Table 6.6 configurations; commit the two `*.json`
fixtures (or make `cross_check_all` regenerate them); and soften `PAPER.md:194` to describe exactly which
values are computed, which are derived algebraically, and which are pinned references.

---

#### **F3 — MAJOR: the κ = 0.15 claim is quantitatively wrong (">13%" vs. actual 8.4%)**

`README.md:74` and `PAPER.md:288` both claim:

> *"even at κ = 0.15 (15% residual locate cost), `SFP` at (1.25, 2.3) still beats `OW` at (1.8, 8.5)
> cleanly by **> 13%**."*

No script contains a κ sweep. I computed both sides using the repository's **own** `theory_vow_exact`:

```
M=  200000: OW(1.8,8.5) a(0.15)=1.9862 | SFP(1.25,2.3) a(0.15)=1.8169 | gain=8.53%
M= 1000000: OW(1.8,8.5) a(0.15)=1.9827 | SFP(1.25,2.3) a(0.15)=1.8169 | gain=8.36%
```

The SFP side is a **closed form** (hence exact and seed-independent): `α(0.15) = 1.816872`, which I
derived independently from the `sfpDistYield` definition and which agrees to 4 decimal places.

**The true figure is ≈ 8.4%, not > 13%.** Even optimizing both families freely at κ = 0.15 reaches only
≈ 9.1%. This is a material overstatement of the paper's central *practical* advantage claim, in the very
section titled "Honest Scope Boundaries."

**Fix:** correct both occurrences to ≈ 8.4% (stating the parameter points and the estimator's sample
count), or re-derive the intended comparison if different parameter points were meant.

---

#### **F4 — MODERATE: `PAPER.md:255`'s "quadrature grid density" explanation is factually wrong**

The footnote explains the `1.1277 / 2.4410` vs. `1.1290 / 2.4374` discrepancy as arising
*"by quadrature grid density … vs. high-order adaptive quadrature."*

The `1.1277 / 1.9706 / 2.4410` triple is exactly `theory_vow_exact("OW", 2.25, 10, M=80000, seed=777)` —
reproducible bit-for-bit. The difference is **Monte-Carlo sampling noise at `M = 80,000`** (9–10σ from the
high-sample value), not grid density. **There is no grid.** This footnote would not survive referee
scrutiny, because it offers a confident mechanistic explanation for what is actually estimator variance.

**Fix:** replace with an honest statement of Monte-Carlo sample size and standard error.

---

#### **F5 — MODERATE: Table 6.7's `KF` optimum is unsupported by any optimizer**

`PAPER.md:273` / `README.md:49` report Keep-First as `2.2528` at an **"Optimal (c₁*, β*)" of `(1.65, 5.0)`**.
Part 4C of `vow_theory_check.py` (lines 548–570) searches **only `OW` and `FIFO`** — there is no KF
optimizer. `(1.65, 5.0)` is simply one of three hardcoded simulation configurations (lines 223–225).

A high-precision evaluation puts the true KF collect optimum at **≈ 2.238 near (1.55, 4.0)**, with the
value at the reported point being `2.2476`. Separately, the full-backtrack entry **`2.855` matches neither
the script's own output (`2.8584`) nor the high-precision value (`2.8536`)**.

Presenting a non-optimized point in a column headed "Optimal `(c₁*, β*)`" is a labeling error that
understates KF — i.e. it flatters the paper's own `SFP`/`FIFO` comparison.

**Fix:** either run a genuine KF optimization or relabel the KF row as an evaluated reference point rather
than an optimum, and reconcile `2.855`.

---

#### **F6 — MINOR: Table 6.7 argmins are min-of-noise and biased low**

The OW/FIFO rows reproduce bit-for-bit (same `M`, same seeds), but at high precision the α-surfaces are
flat to within the estimator noise, so taking an argmin over a noisy grid systematically selects a
downward fluctuation:

| Reported | True value | Note |
|---|---|---|
| OW `1.8800` at `(1.60, 8.0)` | `1.8822` | `(1.55,8.0)`, `(1.65,8.0)`, `(1.60,8.5)` all land in `1.8822–1.8832`; argmin unresolved |
| FIFO `1.4959` at `(1.15, 4.0)` | `≈1.5038` | biased low by ≈0.5% |
| FIFO `2.3207` at `(2.45, 6.0)` | `≈2.3282` | same bias |

Relatedly, the OW re-optimized total `2.4358` vs. the `2.4374` baseline — reported as a **`+0.07%` gain**
(`README.md:51`, `PAPER.md:275`) — is **pure noise**: at `M = 2×10⁶` the two points differ by < 0.0005.

**Fix:** raise `M` for the optimizer, report argmins with uncertainty, and withdraw the `+0.07%` cell (or
mark it "within noise"). The headline `+20.4%` SFP gain is **not** affected — SFP is closed-form.

---

#### **F7 — MINOR: "24.8% faster than `OW`" contradicts the paper's own Table 6.6**

`README.md:75` and `PAPER.md:289` state that the optimal-cutoff `SFP` run beats `OW` by **24.8%**.
Table 6.6's own entries give `OW = 2.1407` and `SFP = 1.6330`, i.e. **23.7%** work reduction (or 31.1% as a
speedup ratio). Neither reading yields 24.8%. **Fix:** recompute from the table, or state the baseline used.

---

#### **F8 — MINOR: `c₃* ≈ 4.5 at w = 64` is arithmetically off**

`README.md:75` gives `c₃* = ln(c₁²w) ≈ 4.5` at `w = 64`. With `c₁ = 1.07`:
`ln(1.07² × 64) = ln(73.27) = 4.294`. The simulations did run at `c₃ = 4.5`, so the *experiment* is fine;
the *formula evaluation* quoted beside it is not. **Fix:** state `≈ 4.29` (and note the sims used 4.5).

---

#### **F9 — MINOR: unanchored figure in the Table 6.5 footnote**

`PAPER.md:255` cites `SFP` "falling from `1.8384` at `w = 128` to `1.6447` at `w = 256`." The value
`1.8384` appears in no table in the document. **Fix:** add the supporting row or cite its source.

---

#### **N1 — NIT: `README.md:113` publishes `--inadvisably-no-sandbox` without context**

The Build & Mechanical Check block presents
`lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` as *the* command. A reader
on a machine with `bwrap` available should use the sandboxed form. The flag was needed here only because
`bwrap` is absent locally. **Fix:** show the plain `--paranoid` command first and add a one-line note that
`--inadvisably-no-sandbox` is a fallback when `bubblewrap` is unavailable.

---

#### **N2 — NIT: compressed cubic-regime phrasing in `README.md`**

`README.md:16` and the Theorem 4 table row bundle two distinct Lean results — the `ρ → ∞` asymptotic
`Γ(4/3)(6N/(θm²))^{1/3}` and the finite bound `∀ρ ≥ 4, dimlessWallTime ρ < 1` — into a single clause
reading as though the cubic formula itself is certified at `ρ ≥ 4`. `formalization.yaml:46–48` separates
them correctly; `PAPER.md:111–113` also separates them correctly. **Fix:** mirror the YAML phrasing in the
README. (Flagged for precision only; both underlying claims are proved.)

---

## 4. Gate 4 — Palomar v0.4 & Publishing-Guide Compliance · **PASS**

### 4.1 `formalization.yaml` schema conformance

```
version: v0.4                                    ✅
top-level keys: alignment, automation, classification, fidelity, project,
                related_formalizations, review, sources, status, version
project.authors:                 ['Saurabh Kumar']   <class 'str'>   ✅ plain strings
project.responsible_maintainers: ['Saurabh Kumar']                   ✅ plain strings
classification.arxiv[0]:         cs.CR                               ✅ first
automation.methods order:        ['manual', 'agent']                 ✅ manual first
status.sorry_count:              0                                   ✅
status.axioms:                   ['propext','Quot.sound','Classical.choice'] ✅
status.main_results:             9                                   ✅
alignment.statements:            9, all status 'proved'              ✅
```

### 4.2 v0.4 cross-field rule for `original-proof`

The guide requires: when `sources` includes `type: "original-proof"`, **every** entry must use
`relationship: "other"` or `"background"`.

```
original-proof | other      | participated
paper          | background | not-contacted   (×7)
other          | background | not-contacted
book           | background | not-contacted
paper          | background | not-contacted
```

**11/11 compliant.** ✅ Per-theorem originality vs. formalization is explained cleanly in
`sources[0].note` (lines 112–157), `project.description`, `status.scope`, `fidelity.divergences`,
`README.md`, and `PAPER.md` — Theorem 1 is explicitly *"classical stepping stone, not claimed as new
mathematics"*, and Theorem 9(ii) is explicitly a transposition.

### 4.3 Voice-guide compliance

| Rule | Result |
|---|---|
| Zero `tmux` / `unattended` / `datalabs` / local paths / retry-quota jargon in `README.md`, `PAPER.md`, `formalization.yaml`, `CITATION.cff`, `.zenodo.json` | ✅ **CLEAN** (scan found nothing) |
| Palomar never called "peer review" or "journal publication" | ✅ **CLEAN** (no occurrences) |
| Local vs. Palomar verification distinguished | ✅ stated in `README.md:116`, `PAPER.md:306`, `formalization.yaml:473–478, 527–537` |
| AI attribution follows the author-directed pattern | ✅ `README.md:122` and `PAPER.md:306` use the guide's wording verbatim; `automation.methods` lists `manual` first with author-led scoping, then `agent` |
| `cs.CR` first on a cryptographic repo | ✅ (`cs.CR, math.PR, math.CO, cs.LO`; MSC `94A60, 60C05, 68V20, 05C05, 60J27`) |

### 4.4 Supporting metadata

- **`CITATION.cff`** — valid CFF 1.2.0; structured `family-names`/`given-names` + ORCID (correct for the
  CFF schema; the plain-string rule applies to `formalization.yaml`, which complies). ✅
- **`.zenodo.json`** — valid JSON, `creators[0].name = "Kumar, Saurabh"` with ORCID, Apache-2.0. ✅
- **`comparator.json`** — 9 theorem names matching `Solution.lean` exactly; `permitted_axioms` exactly the
  three standard axioms; `definition_names: []`. ✅
- **`.github/workflows/palomar-preflight.yml`** — pinned to PalomarSubmission
  `351a8fde2398f75215fc3e4ada37061d0ef4f151`, `permissions: contents: read`,
  `comparator_config_path: comparator.json`. I verified this pin is **identical across all 14
  `palomar-math` repositories**, so it is a deliberate program-wide pin, not drift. ✅
- **`lean-toolchain`** — `leanprover/lean4:v4.35.0`, matching `lakefile.toml`'s Mathlib `rev = v4.35.0`. ✅
- **`lake-manifest.json`** — project name `vow_parallel_collision` matching `lakefile.toml`. ✅
- **`.gitignore`** — excludes `.lake/`, build artifacts, `__pycache__/`, LaTeX intermediates. ✅

### 4.5 Repository hygiene

- Working tree **clean**; branch **`main`**; 5 commits (`6eae1a2 → 11dc541`).
- **No AI attribution in any commit message** — no `Co-Authored-By: Claude`, no "Generated with Claude
  Code", no session link. ✅ (Complies with the standing rule that commits carry the owner's identity only.)
- Module count claims verified: 21 `VowParallelCollision` modules + `Challenge` + `Solution` = **23 total**
  (`formalization.yaml`, `PAPER.md:305`), and **22 proof/export modules** excluding `Challenge`
  (`README.md:116`, `PAPER.md:306`). Both figures are correct and mutually consistent. ✅

---

## 5. Required Actions

**Blocking (must fix before Palomar submission):**

| ID | Severity | Action |
|---|---|---|
| **F1** | Major | Replace "4-D continuum quadrature" / "high-order adaptive quadrature" with an accurate Monte-Carlo description in all 7 locations (`README.md:43,61,101`; `PAPER.md:51,194,255`; `formalization.yaml:93,362,499,508`). State `M` and seed; attach sampling error to OW/KF/FIFO constants. Keep/strengthen "closed form" for the SFP family. |
| **F2** | Major | Make `PAPER.md:194` true: compute (or explicitly pin, with `M`/seed) `1.9683`/`2.4374`; commit the two missing Table 6.6 configurations; commit the two `*.json` fixtures or make `cross_check_all` self-sufficient; mark `0.4429`, `19.25%`, `1.2381` as algebraically derived. |
| **F3** | Major | Correct the κ = 0.15 comparison from **"> 13%"** to **≈ 8.4%** in `README.md:74` and `PAPER.md:288`. |
| **F4** | Moderate | Rewrite the `PAPER.md:255` footnote: the discrepancy is Monte-Carlo noise at `M = 80,000`, not grid density. |
| **F5** | Moderate | Run a real KF optimization or relabel Table 6.7's KF row as an evaluated point, not an optimum; reconcile `2.855`. |

**Non-blocking (should fix):** **F6** (argmin noise + withdraw `+0.07%`), **F7** (24.8% → 23.7%),
**F8** (`c₃* ≈ 4.29`), **F9** (anchor `1.8384`), **N1** (sandbox-flag context), **N2** (cubic-regime phrasing).

**Explicitly NOT required:** any change to `Challenge.lean`, `Solution.lean`, `VowParallelCollision/**`,
`comparator.json`, or `lakefile.toml`. The frozen SHA-256 **must remain**
`bbfb029bf756ba609b6ab2e6a4adc0aed6fa1efe00075cb6eefef1e23f8e12e8`. No re-proving is needed; after the
documentation edits, re-run the hard gate to confirm the hash and build are untouched.

---

## 6. Auditor's Assessment

The formal artifact is **excellent** and, in my judgment, would survive hostile referee scrutiny at
*Journal of Cryptology* or CRYPTO. Nine substantial theorems — exact finite-`N` Cayley–Abel DP
ancestor-tree laws, an exact `S_N`-equivariant golden-collision symmetry identity replacing vOW's
heuristic `2/N` with `2/(N−1)`, the exact non-DP cycle-trapping law with a `N/d²` ceiling, a cubic
high-parallelism regime for a defined hazard model, and the first rigorous finite-`N` `O(N^{3/2}/√w)`
bounds for both `SFP` and *literal* direct-mapped always-overwrite vOW 1999 — are proved from Mathlib with
no placeholders, no `native_decide`, and nothing but the three standard axioms, confirmed by six
independent kernels. The definition mirror is verbatim, the spec is frozen and under budget, and the
model-vs-algorithm separation in `PAPER.md` §1.2 is more disciplined than most published formalization
papers achieve.

The failure is confined to the companion numerics. The pattern is consistent and worth naming plainly: the
**exact and closed-form results are described accurately or even understated**, while the
**Monte-Carlo results are described with more precision and provenance than they possess** — "quadrature"
for sampling, "optimal" for an unoptimized point, a mechanistic grid-density story for estimator variance,
a `+0.07%` gain inside the noise floor, and one comparison (κ = 0.15) overstated by roughly 5 percentage
points. Because the repository's own framing leans hard on *"Honest Scope Boundaries"* and *"Zero Hype"*,
these lapses cost more credibility than their technical weight warrants, and a referee who checks one of
them will check them all.

The encouraging part: none of this threatens the Lean contribution, the SFP headline (`1.5664`, `+20.4%`)
rests on closed-form algebra that verifies exactly, and the simulation harness itself is sound and
seed-stable — the rows I could re-run reproduced bit-for-bit. Every required fix is an edit to prose,
tables, and script packaging. After **F1–F5** are addressed, I would expect this artifact to pass a
re-audit cleanly and to be a credible Palomar Registry flagship.

**VERDICT: NEEDS_FIX** — documentation-only; the frozen specification and all nine machine-checked proofs
stand.
