#!/usr/bin/env python3
"""
Generate all publication-grade vector PDF figures and booktabs LaTeX table fragments
for `paper/main.tex` from the committed probe and theory-check JSON artifacts.

Inputs (read-only):
  - ../scripts/vow_single_dp_results.json
  - ../scripts/vow_golden_results.json
  - ../scripts/vow_theory_check_results.json
  - Lean 4 module sources under ../VowParallelCollision/, ../Challenge.lean, ../Solution.lean
  (plus deterministic analytic curves matching ../scripts/vow_theory_check.py;
   all empirical numbers are read or computed from JSON, while short qualitative
   regime tags in Tables 1 and 2 are editorial)

Outputs:
  - ../figures/fig_trapping_cubic.pdf
  - ../figures/fig_ig_slot_traffic.pdf
  - ../figures/fig_discipline_tradeoff.pdf
  - ../tables/tab_exact_identities.tex
  - ../tables/tab_single_dp.tex
  - ../tables/tab_vow_comparison.tex
  - ../tables/tab_discipline_optima.tex
  - ../tables/tab_golden_census.tex
  - ../tables/tab_e2e_cutoff.tex
  - ../tables/tab_theorem_map.tex
"""

from __future__ import annotations

import json
import logging
import math
import re
from pathlib import Path

import numpy as np
from scipy import integrate, optimize
from scipy.special import erfcx, gamma as sp_gamma

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import ScalarFormatter


HERE = Path(__file__).resolve().parent
PAPER_DIR = HERE.parent
REPO_DIR = PAPER_DIR.parent
SCRIPTS_DIR = REPO_DIR / "scripts"
FIG_DIR = PAPER_DIR / "figures"
TAB_DIR = PAPER_DIR / "tables"

FIG_DIR.mkdir(parents=True, exist_ok=True)
TAB_DIR.mkdir(parents=True, exist_ok=True)

# Colorblind-safe Okabe-Ito palette; paired with distinct marker shapes and line styles
# so every series remains distinguishable in grayscale as well as color.
BLUE = "#0072B2"
VERMILION = "#D55E00"
TEAL = "#009E73"
PURPLE = "#CC79A7"
AMBER = "#E69F00"
SKY = "#56B4E9"
CHARCOAL = "#2B2B2B"
GRAY = "#6E6E6E"

# Exact LaTeX \textwidth for 11pt letterpaper with 1in margins: 469.755 pt = 6.524 in.
TEXTWIDTH_IN = 6.52


def set_style() -> None:
    logging.getLogger("fontTools").setLevel(logging.ERROR)
    logging.getLogger("fontTools.subset").setLevel(logging.ERROR)
    logging.getLogger("fontTools.ttLib").setLevel(logging.ERROR)
    matplotlib.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["cmr10", "CMU Serif", "DejaVu Serif"],
            "mathtext.fontset": "cm",
            "mathtext.rm": "serif",
            "axes.unicode_minus": False,
            "axes.formatter.use_mathtext": True,
            "font.size": 9.0,
            "axes.labelsize": 9.0,
            "axes.titlesize": 9.2,
            "legend.fontsize": 7.3,
            "xtick.labelsize": 8.0,
            "ytick.labelsize": 8.0,
            "axes.linewidth": 0.65,
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.minor.width": 0.45,
            "ytick.minor.width": 0.45,
            "xtick.direction": "in",
            "ytick.direction": "in",
            "xtick.top": True,
            "ytick.right": True,
            "legend.frameon": True,
            "legend.framealpha": 0.94,
            "legend.edgecolor": "#CCCCCC",
            "legend.fancybox": False,
            "lines.linewidth": 1.35,
            "pdf.fonttype": 42,
            "pdf.compression": 9,
            # Keep exact saved media-box width so all figures render at 1.00x in LaTeX.
            "savefig.bbox": "standard",
        }
    )


# ---------------------------------------------------------------------------
# Deterministic analytic curves (matching scripts/vow_theory_check.py)
# ---------------------------------------------------------------------------
def ig_pdf(x: np.ndarray, c1: float) -> np.ndarray:
    c1_sq = c1 * c1
    return (c1 / np.sqrt(2.0 * np.pi * np.power(x, 3))) * np.exp(
        -c1_sq * np.square(x - 1.0) / (2.0 * x)
    )


def ig_laplace(s: np.ndarray, c1: float) -> np.ndarray:
    c1_sq = c1 * c1
    return np.exp(-c1_sq * (np.sqrt(1.0 + 2.0 * s / c1_sq) - 1.0))


def sfp_metrics(c1: float, beta: float) -> tuple[float, float, float, float]:
    """Return (dist_w, tot_w, alpha_col, alpha_tot) from Theorem 6 exact closed form."""
    p1 = math.sqrt(1.0 + 2.0 / (c1 * c1)) - 1.0
    pb = math.sqrt(1.0 + 2.0 * beta / (c1 * c1)) - 1.0
    dist_w = 0.5 * (c1 * c1) * (2.0 * p1 * pb - p1 * p1)
    tot_w = (beta - 0.5) / (c1 * c1)
    col_s = beta / c1
    loc_s = 2.0 * (beta - 0.5) / (c1 ** 3)
    return dist_w, tot_w, col_s / (2.0 * dist_w), (col_s + loc_s) / (2.0 * dist_w)


def sfp_opt_for_kappa(kappa: float) -> tuple[float, float, float, float, float]:
    """Minimize exact SFP alpha(kappa) = alpha_col + kappa * (alpha_tot - alpha_col)."""
    def obj(params: np.ndarray) -> float:
        c1, beta = float(params[0]), float(params[1])
        if c1 <= 0.1 or beta < 1.0:
            return 1e9
        _, _, ac, at = sfp_metrics(c1, beta)
        return ac + kappa * (at - ac)

    x0 = [1.07 + 1.17 * kappa, 2.20 + 0.63 * kappa]
    res = optimize.minimize(
        obj, x0, method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-12}
    )
    c1_opt, beta_opt = float(res.x[0]), float(res.x[1])
    _, _, ac, at = sfp_metrics(c1_opt, beta_opt)
    return float(res.fun), c1_opt, beta_opt, ac, at


def p_trap_continuum(c: np.ndarray) -> np.ndarray:
    return 1.0 - c * np.sqrt(np.pi / 2.0) * erfcx(c / np.sqrt(2.0))


def hazard_wall_time(m: float, N: float, theta: float) -> float:
    def surv(t: float) -> float:
        lam = (m * m / N) * (
            0.5 * t * t - t / theta + (1.0 - math.exp(-theta * t)) / (theta * theta)
        )
        return math.exp(-min(lam, 700.0))

    val, _ = integrate.quad(surv, 0.0, np.inf, epsabs=1e-10, epsrel=1e-10, limit=250)
    return float(val)


# ---------------------------------------------------------------------------
# Figure 1 (printed Fig. 1): Non-DP Cycle Trapping & High-m Cubic Speedup
# ---------------------------------------------------------------------------
def make_fig_trapping_cubic(theory: dict) -> None:
    trap_fresh = theory["part3_microscopic"]["trap_fresh"]
    single_rows = [
        r for r in theory["part4a_single_check"]
        if r["N"] == 262144 and abs(r["c"] - 16.0) < 1e-6
    ]
    single_rows.sort(key=lambda r: r["m"])

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(TEXTWIDTH_IN, 2.85), dpi=300, layout="constrained"
    )

    # Panel (a): Non-DP cycle trapping p_trap(c), extended cleanly to c = 0
    c_grid = np.linspace(0.0, 4.35, 320)
    y_cont = p_trap_continuum(c_grid)
    c_ub = np.linspace(1.0, 4.35, 220)
    y_ub = 1.0 / (c_ub * c_ub)
    c_lb_max = math.sqrt(2.0 / math.pi)
    c_lb = np.linspace(0.0, c_lb_max, 120)
    y_lb = 1.0 - np.sqrt(np.pi / 2.0) * c_lb

    ax1.plot(c_grid, y_cont, color=BLUE, lw=1.6, ls="-", label="Exact continuum (Thm. 3)", zorder=3)
    ax1.plot(c_ub, y_ub, color=VERMILION, lw=1.25, ls="--", label=r"Universal ceiling $1/c^2$ ($c \geq 1$)", zorder=2)
    ax1.plot(c_lb, y_lb, color=TEAL, lw=1.25, ls="-.", label=r"Schulte-Geers LB $1 - \sqrt{\pi/2}\,c$", zorder=2)

    emp_c = np.array([r["c"] for r in trap_fresh])
    emp_p = np.array([r["emp"] for r in trap_fresh])
    emp_se = np.array([r["se"] for r in trap_fresh])
    ax1.errorbar(
        emp_c, emp_p, yerr=1.96 * emp_se, fmt="o", ms=4.5,
        color=CHARCOAL, mfc="white", mec=CHARCOAL, mew=1.0,
        elinewidth=0.9, capsize=2.2, zorder=5,
        label=r"$4{,}000$ fresh maps (95% CI)",
    )

    ax1.set_xlim(0.0, 4.35)
    ax1.set_ylim(-0.02, 1.04)
    ax1.set_xlabel(r"Dimensionless DP density $c = \theta\sqrt{N}$")
    ax1.set_ylabel(r"Non-DP cycle trapping $p_{\mathrm{trap}}(c)$")
    ax1.set_title("(a) Non-DP cycle trapping phase transition", pad=5)
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax1.legend(loc="upper right", fontsize=7.1, handlelength=1.65, borderpad=0.35)

    # Panel (b): Parallel single-collision wall-clock steps vs m (N=2^18, c=16)
    N = 262144.0
    c = 16.0
    theta = c / math.sqrt(N)  # 1/32
    inv_theta = 1.0 / theta   # 32.0

    m_grid = np.geomspace(1.0, 76.0, 140)
    y_exact = np.array([hazard_wall_time(float(m), N, theta) for m in m_grid])
    y_cubic = sp_gamma(4.0 / 3.0) * np.power(6.0 * N / (theta * np.square(m_grid)), 1.0 / 3.0)
    y_vow = np.sqrt(np.pi * N / 2.0) / m_grid + inv_theta

    ax2.axhline(inv_theta, color=GRAY, lw=0.95, ls=":", zorder=1)
    ax2.text(1.05, inv_theta * 1.10, r"vOW $1/\theta = 32$ delay", fontsize=7.1, color=GRAY, va="bottom")

    ax2.plot(m_grid, y_vow, color=VERMILION, lw=1.35, ls="--",
             label=r"vOW 1999: $\frac{1}{m}\sqrt{\pi N/2} + 1/\theta$", zorder=2)
    ax2.plot(m_grid, y_exact, color=BLUE, lw=1.65, ls="-",
             label="Exact hazard integral (Thm. 4)", zorder=4)
    ax2.plot(m_grid, y_cubic, color=TEAL, lw=1.3, ls="-.",
             label=r"Cubic limit $\Gamma(\frac{4}{3})(\frac{6N}{\theta m^2})^{1/3}$", zorder=3)

    m_emp = np.array([r["m"] for r in single_rows])
    w_emp = np.array([r["emp"] for r in single_rows])
    w_se = np.array([r["se"] for r in single_rows])
    ax2.errorbar(
        m_emp, w_emp, yerr=1.96 * w_se, fmt="o", ms=4.6,
        color=CHARCOAL, mfc="white", mec=CHARCOAL, mew=1.0,
        elinewidth=0.9, capsize=2.2, zorder=6,
        label="Random maps (95% CI)",
    )

    # Highlight 1.88x gap at m = 64 cleanly in open white wedge ABOVE vOW curve and BELOW legend
    r64 = single_rows[-1]
    speedup = r64["vow_pred"] / r64["emp"]
    ax2.annotate(
        "", xy=(64.0, r64["emp"] * 1.07), xytext=(64.0, r64["vow_pred"] * 0.96),
        arrowprops=dict(arrowstyle="<->", color=VERMILION, lw=1.05),
        zorder=7,
    )
    ax2.annotate(
        f"$m = 64$: {speedup:.2f}$\\times$ faster\n({r64['emp']:.1f} vs. {r64['vow_pred']:.1f})",
        xy=(63.0, 44.0),
        xytext=(10.5, 145.0),
        fontsize=7.0, color="#8A3900", ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.8, connectionstyle="arc3,rad=-0.12"),
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7EB", ec=AMBER, lw=0.55),
        zorder=7,
    )

    ax2.set_xscale("log", base=2)
    ax2.set_yscale("log")
    ax2.set_xticks([1, 2, 4, 8, 16, 32, 64])
    ax2.get_xaxis().set_major_formatter(ScalarFormatter())
    ax2.set_xlim(0.85, 96.0)
    ax2.set_ylim(12.5, 1100.0)
    ax2.set_xlabel(r"Parallel processors $m$ ($N = 2^{18},\; c = 16$)")
    ax2.set_ylabel(r"Expected wall-clock steps")
    ax2.set_title(r"(b) High-parallelism cubic wall-clock speedup", pad=5)
    ax2.grid(True, which="major", ls=":", lw=0.45, alpha=0.55)
    ax2.legend(loc="upper right", fontsize=7.0, handlelength=1.6, borderpad=0.32)

    out = FIG_DIR / "fig_trapping_cubic.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


# ---------------------------------------------------------------------------
# Figure 2 (printed Fig. 2): Inverse-Gaussian Slot Traffic & chi^2_1 Masking Tree
# ---------------------------------------------------------------------------
def make_fig_ig_slot_traffic(theory: dict) -> None:
    micro = theory["part3_microscopic"]
    optima = theory["part4c_optima"]

    c1 = 2.25
    s_grid = np.linspace(0.0, 5.4, 400)
    lt_slot_s = np.array([float(k) for k in micro["lt_slot"].keys()])
    lt_slot_emp = np.array([v["emp"] for v in micro["lt_slot"].values()])
    order_s = np.argsort(lt_slot_s)
    lt_slot_s, lt_slot_emp = lt_slot_s[order_s], lt_slot_emp[order_s]

    lt_tside_s = np.array([float(k) for k in micro["lt_tside"].keys()])
    lt_tside_emp = np.array([v["emp"] for v in micro["lt_tside"].values()])
    order_t = np.argsort(lt_tside_s)
    lt_tside_s, lt_tside_emp = lt_tside_s[order_t], lt_tside_emp[order_t]

    mf_tot = optima["mean_field_ref_225_10"]["tot_w"]
    ig_tot = optima["ow_ref_225_10"]["tot_w"]
    mf_gap_pct = 100.0 * (mf_tot / ig_tot - 1.0)
    ig_var = micro["slot_ig_var_theory"]

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(TEXTWIDTH_IN, 2.95), dpi=300, layout="constrained"
    )

    # Panel (a): Slot traffic R_s Laplace transform + clean IG(1, c1^2) density inset
    y_ig = ig_laplace(s_grid, c1)
    y_mf = np.exp(-s_grid)

    ax1.fill_between(s_grid, y_mf, y_ig, color=AMBER, alpha=0.18, zorder=1)
    ax1.plot(s_grid, y_ig, color=BLUE, lw=1.6, ls="-", label=r"Exact $\mathrm{IG}(1, c_1^2)$ (Thm. 7)", zorder=3)
    ax1.plot(s_grid, y_mf, color=VERMILION, lw=1.3, ls="--", label=r"Mean-field $R \equiv 1$ ($e^{-s}$)", zorder=2)
    ax1.scatter(
        lt_slot_s, lt_slot_emp, s=28, color=CHARCOAL, marker="o",
        zorder=4, edgecolors="white", linewidths=0.45,
        label=r"Random maps ($6{,}400$ slots)",
    )

    # Annotate Jensen gap in open lower-left space with comfortable clearance from dashed curve
    ax1.annotate(
        f"Jensen gap:\nmean-field {mf_gap_pct:.1f}%",
        xy=(1.42, 0.258),
        xytext=(0.12, 0.115),
        fontsize=7.0,
        color="#8A3900",
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.8, shrinkA=0, shrinkB=2),
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7EB", ec=AMBER, lw=0.55),
        zorder=6,
    )

    ax1.set_xlim(0.0, 5.35)
    ax1.set_ylim(-0.02, 1.04)
    ax1.set_xlabel(r"Laplace argument $s$")
    ax1.set_ylabel(r"Laplace transform $\mathbb{E}[e^{-s R_s}]$")
    ax1.set_title(r"(a) Direct-mapped slot traffic $R_s$ ($c_1 = 2.25$)", pad=5)
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax1.legend(
        loc="upper right", bbox_to_anchor=(0.99, 0.44),
        handlelength=1.5, borderpad=0.30, labelspacing=0.25, fontsize=7.0
    )

    # Inset: theoretical IG(1, c1^2) density vs R_s === 1 spike (zero tail occlusion, proper x/y labels)
    ax_in = ax1.inset_axes([0.45, 0.56, 0.52, 0.40])
    x_pdf = np.linspace(0.08, 2.75, 300)
    y_pdf = ig_pdf(x_pdf, c1)
    ax_in.fill_between(x_pdf, 0, y_pdf, color=BLUE, alpha=0.14)
    ax_in.plot(x_pdf, y_pdf, color=BLUE, lw=1.25)
    ax_in.axvline(1.0, color=VERMILION, ls="--", lw=1.0)
    ax_in.text(
        1.07, 1.07, r"$R_s\!\equiv\!1$", color=VERMILION, fontsize=7.0, va="top", ha="left"
    )
    # Place concise variance note in open upper-right space well above the tail (f_IG(2.0) < 0.06)
    ax_in.text(
        2.70, 1.07,
        f"mean $1$\n" rf"$\mathrm{{Var}}\!=\!{ig_var:.3f}$",
        fontsize=7.0, ha="right", va="top", color=CHARCOAL,
    )
    ax_in.set_xlim(0.05, 2.75)
    ax_in.set_ylim(0.0, 1.18)
    ax_in.set_xlabel(r"$R_s$", fontsize=7.2, labelpad=1.0)
    ax_in.set_ylabel(r"$f_{\mathrm{IG}}(R_s)$", fontsize=7.2, labelpad=1.5)
    ax_in.tick_params(labelsize=7.0, length=2.0, pad=1.5)
    ax_in.set_xticks([0.5, 1.0, 1.5, 2.0, 2.5])
    ax_in.set_yticks([0.0, 0.5, 1.0])

    # Panel (b): Downstream masking tree C = theta^2 T_side (consistent BLUE for exact theory)
    y_chi2 = 1.0 / np.sqrt(1.0 + 2.0 * s_grid)
    y_exp = 1.0 / (1.0 + s_grid)
    ax2.plot(
        s_grid, y_chi2, color=BLUE, lw=1.6, ls="-",
        label=r"Exact $\chi^2_1$: $(1 + 2s)^{-1/2}$ (Thm. 7)", zorder=3
    )
    ax2.plot(
        s_grid, y_exp, color=TEAL, lw=1.15, ls="-.",
        label=r"Exponential(1): $(1 + s)^{-1}$ (ref.)", zorder=2
    )
    ax2.plot(
        s_grid, y_mf, color=VERMILION, lw=1.15, ls="--",
        label=r"Deterministic $C \equiv 1$: $e^{-s}$ (ref.)", zorder=2
    )
    ax2.scatter(
        lt_tside_s, lt_tside_emp, s=28, color=CHARCOAL, marker="s",
        zorder=4, edgecolors="white", linewidths=0.45,
        label=r"Random maps ($N=2^{17},\,\theta=0.02$)",
    )
    ax2.set_xlim(0.0, 5.35)
    ax2.set_ylim(-0.02, 1.04)
    ax2.set_xlabel(r"Laplace argument $s$")
    ax2.set_ylabel(r"Laplace transform $\mathbb{E}[e^{-s C}]$")
    ax2.set_title(r"(b) Masking tree $C = \theta^2 T_{\mathrm{side}}$", pad=5)
    ax2.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax2.legend(loc="upper right", handlelength=1.7, borderpad=0.35, fontsize=7.0)

    out = FIG_DIR / "fig_ig_slot_traffic.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


# ---------------------------------------------------------------------------
# Figure 3 (printed Fig. 3): Memory Discipline Tradeoff & H&G kappa Curve
# ---------------------------------------------------------------------------
def make_fig_discipline_tradeoff(theory: dict, golden: dict) -> None:
    optima = theory["part4c_optima"]
    exp_a = golden["exp_a_single_version"]

    def get_emp(mode: str, c1: float, c2: float, w_pref: int | None = None) -> dict:
        cands = [
            r for r in exp_a
            if r["mode"] == mode
            and abs(r["c1"] - c1) < 1e-2
            and abs(r["c2"] - c2) < 1e-2
            and abs(r["c3"] - 20.0) < 1e-2
        ]
        if w_pref is not None:
            for r in cands:
                if r["w"] == w_pref:
                    return r
        cands.sort(key=lambda r: r["w"], reverse=True)
        return cands[0]

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(TEXTWIDTH_IN, 3.35), dpi=300, layout="constrained"
    )

    # Panel (a): (alpha_collect, alpha_total) Pareto tradeoff plane
    k_grid = np.linspace(0.0, 1.0, 120)
    sfp_front_ac = []
    sfp_front_at = []
    for k in k_grid:
        _, _, _, ac, at = sfp_opt_for_kappa(float(k))
        sfp_front_ac.append(ac)
        sfp_front_at.append(at)
    ax1.plot(
        sfp_front_ac, sfp_front_at, color=BLUE, lw=1.65, ls="-", zorder=2,
        label="SFP exact Pareto (Thm. 6)",
    )

    # Pure Fill-w (beta=1) exact slice curve kept neatly inside x <= 2.00 and y <= 5.10
    c1_b1 = np.linspace(0.73, 1.32, 120)
    b1_ac = [sfp_metrics(float(c), 1.0)[2] for c in c1_b1]
    b1_at = [sfp_metrics(float(c), 1.0)[3] for c in c1_b1]
    ax1.plot(b1_ac, b1_at, color=SKY, lw=1.15, ls=":", zorder=1, label=r"SFP $\beta = 1$ exact slice")

    ow_ref = optima["ow_ref_225_10"]
    ow_col = optima["ow_best_collect"]
    kf_col = optima["kf_best_collect"]
    kf_tot = optima["kf_best_total"]
    sfp_b1 = optima["sfp_beta1"]
    sfp_col = optima["sfp_best_collect"]
    sfp_tot = optima["sfp_best_total"]
    fifo_col = optima["fifo_best_collect"]
    fifo_tot = optima["fifo_best_total"]

    # Continuum theory optima (filled markers) + dashed connectors between kappa=0 and kappa=1 optima
    ax1.scatter([ow_ref["alpha_col"], ow_col["alpha_col"]], [ow_ref["alpha_tot"], ow_col["alpha_tot"]],
                color=VERMILION, marker="D", s=34, zorder=5)
    ax1.plot([ow_col["alpha_col"], ow_ref["alpha_col"]], [ow_col["alpha_tot"], ow_ref["alpha_tot"]],
             color=VERMILION, lw=1.0, ls="--", alpha=0.80, zorder=2)

    ax1.scatter([kf_col["alpha_col"], kf_tot["alpha_col"]], [kf_col["alpha_tot"], kf_tot["alpha_tot"]],
                color=PURPLE, marker="^", s=38, zorder=5)
    ax1.plot([kf_col["alpha_col"], kf_tot["alpha_col"]], [kf_col["alpha_tot"], kf_tot["alpha_tot"]],
             color=PURPLE, lw=1.0, ls="--", alpha=0.80, zorder=2)

    ax1.scatter([sfp_col["alpha_col"], sfp_tot["alpha_col"]], [sfp_col["alpha_tot"], sfp_tot["alpha_tot"]],
                color=BLUE, marker="o", s=34, zorder=5)
    ax1.scatter([sfp_b1["alpha_col"]], [sfp_b1["alpha_tot"]],
                color=SKY, marker="*", s=74, edgecolors=BLUE, linewidths=0.6, zorder=6)

    ax1.scatter([fifo_col["alpha_col"], fifo_tot["alpha_col"]], [fifo_col["alpha_tot"], fifo_tot["alpha_tot"]],
                color=TEAL, marker="s", s=32, zorder=5)
    ax1.plot([fifo_col["alpha_col"], fifo_tot["alpha_col"]], [fifo_col["alpha_tot"], fifo_tot["alpha_tot"]],
             color=TEAL, lw=1.0, ls="--", alpha=0.80, zorder=2)

    # Empirical random-map check points (Table 5) with +/- 1 SE error bars (open white-filled markers)
    emp_sfp_b1 = get_emp("SFP", math.sqrt(2.0 / 3.0), 1.0, 128)
    emp_specs = [
        (get_emp("OW", 2.25, 10.0, 256), VERMILION, "D"),
        (get_emp("OW", 1.65, 8.5, 128), VERMILION, "D"),
        (get_emp("KF", 1.65, 5.0, 128), PURPLE, "^"),
        (get_emp("SFP", 1.07, 2.20, 256), BLUE, "o"),
        (get_emp("SFP", 2.25, 2.85, 128), BLUE, "o"),
        (emp_sfp_b1, SKY, "*"),
        (get_emp("FIFO", 1.25, 5.0, 256), TEAL, "s"),
        (get_emp("FIFO", 2.50, 8.0, 128), TEAL, "s"),
    ]
    for rec, col, mk in emp_specs:
        ax1.errorbar(
            rec["alpha_collect"], rec["alpha_total"],
            xerr=rec["se_alpha_collect"], yerr=rec["se_alpha_total"],
            fmt=mk, ms=4.8 if mk != "*" else 6.8,
            mfc="white", mec=col, ecolor=col, elinewidth=0.85, capsize=1.8, mew=1.0,
            zorder=7,
        )

    # Concise direct callouts (all numeric literals read from JSON, zero overlap)
    ax1.annotate(
        f"SFP opt ({sfp_col['alpha_col']:.4f})",
        xy=(sfp_col["alpha_col"], sfp_col["alpha_tot"]),
        xytext=(1.39, 4.18), fontsize=7.0, color=BLUE,
        arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.65),
    )
    ax1.annotate(
        r"SFP $\beta\!=\!1$ min" "\n" r"($3\sqrt{6}/4$)",
        xy=(sfp_b1["alpha_col"], sfp_b1["alpha_tot"]),
        xytext=(1.39, 4.92), fontsize=7.0, color=BLUE, va="center",
        arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.65),
    )
    ax1.annotate(
        r"$\beta\!=\!1$ emp ($w\!=\!128$, $c_3\!=\!20$)",
        xy=(emp_sfp_b1["alpha_collect"], emp_sfp_b1["alpha_total"]),
        xytext=(1.94, 5.08), fontsize=6.9, color="#1D6F9A", va="center", ha="left",
        arrowprops=dict(arrowstyle="-", color=SKY, lw=0.7),
    )
    ax1.annotate(
        "vOW 99", xy=(ow_ref["alpha_col"], ow_ref["alpha_tot"]),
        xytext=(2.05, 2.24), fontsize=7.0, color=VERMILION,
        arrowprops=dict(arrowstyle="-", color=VERMILION, lw=0.65),
    )

    # Explicit shape->discipline + fill legend placed in completely open right-middle rectangle
    # (x in [2.05, 2.66], y in [3.32, 4.55]: right of beta=1 slice, above KF, below emp star).
    legend_handles = [
        Line2D([0], [0], color=BLUE, lw=1.6, marker="o", ms=4.5, label="SFP (exact)"),
        Line2D([0], [0], color=SKY, lw=1.15, ls=":", marker="*", ms=6.5, mec=BLUE, mfc=SKY, label=r"SFP $\beta\!=\!1$"),
        Line2D([0], [0], color=VERMILION, lw=1.1, ls="--", marker="D", ms=4.5, label="OW (MC)"),
        Line2D([0], [0], color=PURPLE, lw=1.1, ls="--", marker="^", ms=4.8, label="KF (MC)"),
        Line2D([0], [0], color=TEAL, lw=1.1, ls="--", marker="s", ms=4.3, label="FIFO (MC)"),
        Line2D([0], [0], color="none", marker="o", ms=4.5, mfc=CHARCOAL, mec=CHARCOAL, label="Filled: theory"),
        Line2D([0], [0], color="none", marker="o", ms=4.5, mfc="white", mec=CHARCOAL, mew=1.0, label=r"Open: emp ($\pm 1$ SE)"),
    ]
    ax1.legend(
        handles=legend_handles,
        loc="center right",
        bbox_to_anchor=(0.99, 0.61),
        fontsize=6.7,
        handlelength=1.4,
        borderpad=0.26,
        labelspacing=0.20,
        ncol=1,
    )

    ax1.set_xlim(1.36, 2.68)
    ax1.set_ylim(2.05, 5.25)
    ax1.set_xlabel(r"Collect-only work $\alpha_{\mathrm{collect}}$ ($\kappa = 0$)")
    ax1.set_ylabel(r"Full-backtrack total work $\alpha_{\mathrm{total}}$ ($\kappa = 1$)")
    ax1.set_title("(a) Memory-discipline Pareto plane", pad=5)
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)

    # Panel (b): Hansel & Gretel residual locate-cost kappa in [0, 1] tradeoff (SFP vs OW)
    kappa_grid = np.linspace(0.0, 1.0, 150)
    sfp_env = np.array([sfp_opt_for_kappa(float(k))[0] for k in kappa_grid])

    ow_lines = []
    for key in ("ow_ref_225_10", "ow_best_collect", "ow_best_total"):
        rec = optima[key]
        ow_lines.append((rec["alpha_col"], rec["alpha_tot"] - rec["alpha_col"]))
    for rec in theory["part4b_golden_check"]:
        if rec["mode"] == "OW":
            ow_lines.append((rec["th_ac"], rec["th_at"] - rec["th_ac"]))
    ow_env = np.min(
        np.array([ac + kappa_grid * dl for ac, dl in ow_lines]), axis=0
    )
    ow_ref_line = ow_ref["alpha_col"] + kappa_grid * (ow_ref["alpha_tot"] - ow_ref["alpha_col"])

    k15_data = optima["kappa_015"]
    sfp_k15_opt = k15_data["sfp_opt"]["alpha_k15"]
    ow_k15_opt = k15_data["ow_opt"]["alpha_k15"]
    gain_k0_ref = 100.0 * (1.0 - sfp_col["alpha_col"] / ow_ref["alpha_col"])
    gain_k0_tuned = 100.0 * (1.0 - sfp_col["alpha_col"] / ow_col["alpha_col"])
    gain_k15_fixed = k15_data["gain_fixed_pct"]
    gain_k15_opt = k15_data["gain_opt_pct"]

    ax2.axvspan(0.05, 0.25, color=SKY, alpha=0.14, zorder=0, label=r"Low-locate band ($\kappa \in [0.05, 0.25]$)")
    mask_win = sfp_env < ow_env
    ax2.fill_between(kappa_grid, sfp_env, ow_env, where=mask_win, color=BLUE, alpha=0.12, zorder=1)

    ax2.plot(kappa_grid, ow_ref_line, color=VERMILION, lw=1.25, ls=":",
             label="OW vOW 99 (2.25, 10)", zorder=3)
    ax2.plot(kappa_grid, ow_env, color=VERMILION, lw=1.55, ls="--",
             label="OW re-optimized envelope", zorder=4)
    ax2.plot(kappa_grid, sfp_env, color=BLUE, lw=1.75, ls="-",
             label="SFP exact envelope (Thm. 6)", zorder=5)

    ax2.scatter([0.0, 0.15, 1.0],
                [sfp_col["alpha_col"], sfp_k15_opt, sfp_tot["alpha_tot"]],
                color=BLUE, s=26, zorder=6)
    ax2.scatter([0.0, 0.15, 1.0],
                [ow_ref["alpha_col"], ow_k15_opt, ow_ref["alpha_tot"]],
                color=VERMILION, marker="D", s=24, zorder=6)

    # Callouts in open lower-right area (all values dynamically read from JSON)
    ax2.annotate(
        rf"$\kappa = 0$: $-{gain_k0_ref:.1f}\%$ vs. vOW 99"
        "\n"
        rf"($-{gain_k0_tuned:.1f}\%$ vs. tuned OW)",
        xy=(0.01, 0.5 * (sfp_col["alpha_col"] + ow_col["alpha_col"])),
        xytext=(0.27, 1.56),
        fontsize=6.9, color=BLUE, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=0.75),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec=BLUE, lw=0.45, alpha=0.95),
        zorder=7,
    )
    ax2.annotate(
        rf"$\kappa = 0.15$: $-{gain_k15_fixed:.1f}\%$ / $-{gain_k15_opt:.1f}\%$",
        xy=(0.15, 0.5 * (sfp_k15_opt + ow_k15_opt)),
        xytext=(0.39, 1.86),
        fontsize=6.9, color=CHARCOAL, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=CHARCOAL, lw=0.75),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec="#AAAAAA", lw=0.45, alpha=0.95),
        zorder=7,
    )
    ax2.annotate(
        rf"$\kappa = 1$: full BT"
        "\n"
        rf"({sfp_tot['alpha_tot']:.2f} vs. {ow_ref['alpha_tot']:.2f})",
        xy=(0.995, sfp_tot["alpha_tot"] - 0.02),
        xytext=(0.64, 2.09),
        fontsize=6.9, color=CHARCOAL, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=GRAY, lw=0.7),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#CCCCCC", lw=0.45, alpha=0.95),
        zorder=7,
    )

    ax2.set_xlim(-0.04, 1.05)
    ax2.set_ylim(1.40, 2.98)
    ax2.set_xlabel(r"Shared residual locate-cost factor $\kappa$")
    ax2.set_ylabel(r"Effective work $\alpha(\kappa) = \alpha_{\mathrm{collect}} + \kappa\,\alpha_{\mathrm{locate}}$")
    ax2.set_title(r"(b) Shared-$\kappa$ locate tradeoff (SFP vs. OW)", pad=5)
    ax2.grid(True, ls=":", lw=0.45, alpha=0.55)
    # Place legend cleanly to the right of the H&G shaded band (x > 0.25, y > 2.48)
    ax2.legend(
        loc="upper right",
        fontsize=6.8,
        handlelength=1.45,
        borderpad=0.28,
        labelspacing=0.24,
    )

    out = FIG_DIR / "fig_discipline_tradeoff.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


# ---------------------------------------------------------------------------
# Booktabs LaTeX Table Generators (all empiricals from JSON; unified siunitx style)
# ---------------------------------------------------------------------------
def write_tex(name: str, content: str) -> None:
    path = TAB_DIR / name
    path.write_text(content.strip() + "\n", encoding="utf-8")
    print(f"Wrote {path}")


def make_tab_exact_identities(theory: dict) -> None:
    p1 = theory["part1_exact_finite_N"]
    trap = theory["part3_microscopic"]["trap_fresh"]

    # Derive configuration counts directly from JSON keys (single_tree_N{N}_d{d}, joint_pair_N{N}_d{d}, p_trap_N{N}_d{d})
    st_pairs = sorted(
        tuple(int(x) for x in re.match(r"single_tree_N(\d+)_d(\d+)$", k).groups())
        for k in p1 if k.startswith("single_tree_")
    )
    jp_pairs = sorted(
        tuple(int(x) for x in re.match(r"joint_pair_N(\d+)_d(\d+)$", k).groups())
        for k in p1 if k.startswith("joint_pair_")
    )
    pt_pairs = sorted(
        tuple(int(x) for x in re.match(r"p_trap_N(\d+)_d(\d+)$", k).groups())
        for k in p1 if k.startswith("p_trap_")
    )

    st_nd = ", ".join(f"({N},{d})" for N, d in st_pairs)
    st_cfg = " / ".join(f"{N**(N - d - 1):,}".replace(",", "{,}") for N, d in st_pairs)
    jp_nd = ", ".join(f"({N},{d})" for N, d in jp_pairs)
    jp_cfg = " / ".join(f"{N**(N - d - 2):,}".replace(",", "{,}") for N, d in jp_pairs)

    # Use two cleanly typed tabular blocks stacked inside the single table float so Panel A
    # and Panel B each have exact column types and decimal alignment.
    lines = [
        r"\begin{tabular}{@{}llccc@{}}",
        r"\toprule",
        r"\multicolumn{5}{@{}l}{\textit{Panel A: Exhaustive rational checks over all finite maps (\code{fractions.Fraction})}} \\",
        r"\midrule",
        r"Identity verified & $(N, d)$ & Map configs & Exact value / status & Max err \\",
        r"\midrule",
        rf"Single tree (\code{{singleTreeProb}}) & ${st_nd}$ & ${st_cfg}$ & exact match & $0$ \\",
        rf"Joint pair (\code{{jointTreeProb}}) & ${jp_nd}$ & ${jp_cfg}$ & exact match & $0$ \\",
    ]
    for N, d in pt_pairs:
        total_pairs = f"{N**(N + 1):,}".replace(",", "{,}")
        val = p1[f"p_trap_N{N}_d{d}"]
        lines.append(
            rf"Trapping $p_{{\mathrm{{trap}}}}({N}, {d})$ & $({N}, {d})$ & ${total_pairs}$ & ${val}$ & $0$ \\"
        )
    lines.extend([
        r"\bottomrule",
        r"\end{tabular}",
        r"\par\vspace{5pt}",
        r"\begin{tabular}{@{}S[table-format=1.2] S[table-format=1.5(3)] S[table-format=1.5] S[table-format=+1.2] S[table-format=1.5]@{}}",
        r"\toprule",
        r"\multicolumn{5}{@{}l}{\textit{Panel B: Fresh-map non-DP cycle trapping at $N = 2^{16}$ ($4{,}000$ maps per $c$)}} \\",
        r"\midrule",
        r"{$c = \theta\sqrt{N}$} & {Emp.\ $p_{\mathrm{trap}}$ (SE)} & {Continuum (Thm.~3)} & {$z$-score} & {$\min(1, 1/c^2)$} \\",
        r"\midrule",
    ])
    for row in trap:
        c = row["c"]
        ub = min(1.0, 1.0 / (c * c))
        lines.append(
            f"{c:.2f} & {row['emp']:.5f} +- {row['se']:.5f} & {row['theory']:.5f} & {row['z']:+.2f} & {ub:.5f} \\\\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_exact_identities.tex", "\n".join(lines))


def make_tab_single_dp(single: dict, theory: dict) -> None:
    s_rows = single["single_collision"]
    th_map = {
        (r["N"], r["c"], r["m"]): r for r in theory["part4a_single_check"]
    }
    lookup = {
        (r["N"], r["c"], r["m"], r["c3"], r["table_w"]): r for r in s_rows
    }

    # Compute cutoff savings dynamically from JSON
    r_c8_leg = lookup[(65536, 8.0, 1, 20.0, None)]
    r_c8_opt = lookup[(65536, 8.0, 1, 5.0, None)]
    c3_save_pct = 100.0 * (r_c8_opt["mean_wall"] / r_c8_leg["mean_wall"] - 1.0)

    def make_mech(tag: str, key: tuple, r: dict, th: dict | None) -> str:
        N, c, m, c3, tw = key
        rho = m / c
        inv_theta = math.sqrt(N) / c
        if tag == "low_c1":
            return rf"self ${100*r['self_coll_first_frac']:.0f}\%$, ${r['mean_aborts']:.1f}$ aborts"
        if tag == "low_c4":
            return rf"self ${100*r['self_coll_first_frac']:.1f}\%$, trapping"
        if tag == "c3_leg":
            return rf"legacy $c_3 = {c3:g}$ waste"
        if tag == "c3_opt":
            return rf"$c_3^* \approx 2\ln {c:g}$ (${c3_save_pct:+.1f}\%$)"
        if tag == "par_1":
            return rf"classical ($\rho = 1/{int(round(1/rho))}$)"
        if tag == "par_4":
            return rf"transition ($\rho = 1/{int(round(1/rho))}$)"
        if tag == "par_16":
            return rf"beats $1/\theta = {inv_theta:g}$ ($\rho={rho:g}$)"
        if tag == "par_64":
            return rf"cubic ${th['cubic_asymp']:.1f}$ ($\rho={rho:g}$)"
        if tag == "large_N":
            z = abs(r["mean_wall"] - th["our_exact_integral"]) / r["se_wall"]
            return rf"within ${z:.1f}\,\mathrm{{SE}}$"
        if tag == "low_w":
            return rf"overwrite loss ($w = {tw}$)"
        raise ValueError(tag)

    selected = [
        ("Low-$c$", (65536, 1.0, 1, 20.0, None), "low_c1"),
        ("Low-$c$", (65536, 4.0, 1, 20.0, None), "low_c4"),
        ("Cutoff", (65536, 8.0, 1, 20.0, None), "c3_leg"),
        (r"\textbf{Opt.\ $c_3$}", (65536, 8.0, 1, 5.0, None), "c3_opt"),
        ("Parallel", (262144, 16.0, 1, 20.0, None), "par_1"),
        ("Parallel", (262144, 16.0, 4, 20.0, None), "par_4"),
        (r"\textbf{High-$m$}", (262144, 16.0, 16, 20.0, None), "par_16"),
        (r"\textbf{High-$m$}", (262144, 16.0, 64, 20.0, None), "par_64"),
        ("Large-$N$", (1048576, 32.0, 16, 20.0, None), "large_N"),
        ("Low-$w$", (262144, 16.0, 4, 20.0, 8), "low_w"),
    ]

    # Exact 8 columns (fixing previous 9-column mismatch so Mechanism is left-aligned)
    lines = [
        r"\begin{tabular}{@{}ll S[table-format=5.1(4.1)] S[table-format=4.1] S[table-format=3.1] S[table-format=2.3] S[table-format=1.3] l@{}}",
        r"\toprule",
        r"Regime & $(N, c, m, c_3, w)$ & {Emp.\ steps} & {vOW 99} & {Hazard} & {E/vOW} & {E/Haz} & Mechanism \\",
        r"\midrule",
    ]
    for label, key, tag in selected:
        r = lookup[key]
        N, c, m, c3, tw = key
        exp2 = int(round(math.log2(N)))
        w_str = r"\infty" if tw is None else str(tw)
        params = rf"$(2^{{{exp2}}}, {c:g}, {m}, {c3:g}, {w_str})$"
        th = th_map.get((N, c, m)) if (tw is None and c3 >= 15.0) else None
        mech = make_mech(tag, key, r, th)

        emp_cell = f"{r['mean_wall']:.1f} +- {r['se_wall']:.1f}"
        vow_cell = f"{r['vow_pred']:.1f}"
        rat_vow = f"{r['ratio']:.3f}"
        if th is not None:
            haz_cell = f"{th['our_exact_integral']:.1f}"
            rat_haz = f"{r['mean_wall'] / th['our_exact_integral']:.3f}"
        else:
            haz_cell = "{---}"
            rat_haz = "{---}"

        if "High-$m$" in label:
            emp_cell = rf"\bfseries {emp_cell}"
            if th is not None:
                haz_cell = rf"\bfseries {haz_cell}"
                rat_haz = rf"\bfseries {rat_haz}"
            rat_vow = rf"\bfseries {rat_vow}"
        elif "Opt." in label:
            emp_cell = rf"\bfseries {emp_cell}"

        lines.append(
            f"{label} & {params} & {emp_cell} & {vow_cell} & {haz_cell} & {rat_vow} & {rat_haz} & {mech} \\\\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_single_dp.tex", "\n".join(lines))


def make_tab_vow_comparison(theory: dict, golden: dict) -> None:
    opt = theory["part4c_optima"]
    mf = opt["mean_field_ref_225_10"]
    ig = opt["ow_ref_225_10"]
    emp_sv = [
        r for r in golden["exp_a_single_version"]
        if r["mode"] == "OW" and r["N"] == 4194304 and abs(r["c1"] - 2.25) < 1e-6
    ][0]
    emp_e2e = [
        r for r in golden["exp_b_end_to_end"]
        if r["mode"] == "OW" and abs(r["c1"] - 2.25) < 1e-6
    ][0]

    mf_diff_pct = 100.0 * (mf["tot_w"] / ig["tot_w"] - 1.0)
    emp_loc_frac = 100.0 * emp_sv["locate_sqrtNw"] / (
        emp_sv["collect_sqrtNw"] + emp_sv["locate_sqrtNw"]
    )
    e2e_se_vw = emp_e2e["se_versions"] * emp_e2e["w"] / emp_e2e["N"]

    # Dedicated Method column so numeric columns remain strictly decimal-aligned.
    lines = [
        r"\begin{tabular}{@{}l S[table-format=2.2] S[table-format=2.4] S[table-format=2.4(2)] l S[table-format=2.4(3)]@{}}",
        r"\toprule",
        r"Quantity (at $c_1 = 2.25,\; \beta = 10$) & {vOW 99} & {Mean-field} & {$\mathrm{IG}(1, c_1^2)$} & Method & {Random maps} \\",
        r"\midrule",
        rf"Total collisions / $w$ & 1.3 & {mf['tot_w']:.4f} & \bfseries {ig['tot_w']:.4f} & 1-D quad & {emp_sv['tot_col_w']:.4f} +- {emp_sv['se_tot_col_w']:.4f} \\",
        rf"\quad\textit{{(vs.\ $\mathrm{{IG}}$ theory)}} & {{}} & {{${mf_diff_pct:+.1f}\%$}} & {{}} & & {{}} \\",
        rf"Distinct collisions / $w$ & 1.1 & {{---}} & \bfseries {ig['dist_w']:.4f} +- {ig['se_dist_w']:.4f} & 4-D MC & {emp_sv['dist_col_w']:.4f} +- {emp_sv['se_dist_w'] if 'se_dist_w' in emp_sv else emp_sv['se_dist_col_w']:.4f} \\",
        rf"Expected versions $\cdot (w/N)$ & 0.45 & {{---}} & \bfseries {ig['vers_w_over_N']:.4f} +- {ig['se_vers_w_over_N']:.4f} & 4-D MC & {emp_e2e['versions_w_over_N']:.4f} +- {e2e_se_vw:.4f} \\",
        rf"Locate fraction ($\%$) & 20 & {100.0*mf['locate_frac']:.2f} & \bfseries {100.0*ig['locate_frac']:.2f} & 1-D quad & {emp_loc_frac:.2f} \\",
        rf"Total work $\alpha_{{\mathrm{{total}}}}$ & {{$< 2.5$}} & {{---}} & \bfseries {ig['alpha_tot']:.4f} +- {ig['se_alpha_tot']:.4f} & 4-D MC / 1-D quad & {emp_sv['alpha_total']:.4f} +- {emp_sv['se_alpha_total']:.4f} \\",
        r"\bottomrule",
        r"\end{tabular}",
    ]
    write_tex("tab_vow_comparison.tex", "\n".join(lines))


def make_tab_discipline_optima(theory: dict) -> None:
    opt = theory["part4c_optima"]
    ref_c = opt["ow_ref_225_10"]["alpha_col"]
    ref_t = opt["ow_ref_225_10"]["alpha_tot"]

    def fmt_gain(val: float, ref: float, force_text: str | None = None) -> str:
        if force_text is not None:
            return "{" + force_text + "}"
        g = 100.0 * (1.0 - val / ref)
        return f"{g:+.1f}"

    def fmt_val(rec: dict, key: str, se_key: str, bold: bool = False, mark: str = "") -> str:
        v = rec[key]
        se = rec[se_key]
        core = f"{v:.4f}" if se == 0.0 else f"{v:.4f} +- {se:.4f}"
        if mark:
            core = core + mark
        return (r"\bfseries " + core) if bold else core

    rows = [
        (
            r"Keep-First (\code{KF})$^{\mathrm{m}}$",
            opt["kf_best_collect"], opt["kf_best_total"],
            False, False, False, None, None, "",
        ),
        (
            r"vOW 99 (\code{OW}, ref)$^{\mathrm{m}}$",
            opt["ow_ref_225_10"], opt["ow_ref_225_10"],
            False, False, False, "base", "base", "",
        ),
        (
            r"vOW 99 (\code{OW}, tuned)$^{\mathrm{m}}$",
            opt["ow_best_collect"], opt["ow_best_total"],
            True, False, False, None, "MC noise", "",
        ),
        (
            r"Pure Fill-$w$ ($\beta\!=\!1$)$^{\mathrm{e}}$",
            opt["sfp_beta1"], opt["sfp_beta1"],
            True, False, True, None, None, "",
        ),
        (
            r"\textbf{Static Fill-Probe (\code{SFP})}$^{\mathrm{e}}$",
            opt["sfp_best_collect"], opt["sfp_best_total"],
            True, False, False, None, None, "",
        ),
        (
            r"FIFO Window$^{\mathrm{m},\dagger}$",
            opt["fifo_best_collect"], opt["fifo_best_total"],
            True, True, False, None, None, r"\textsuperscript{$\ddagger$}",
        ),
    ]

    lines = [
        r"\begin{tabular}{@{}l S[table-format=1.4(2)] c S[table-format=+2.1] S[table-format=1.4(2),table-space-text-post=\textsuperscript{$\ddagger$}] c S[table-format=+2.1]@{}}",
        r"\toprule",
        r"Discipline (capacity $w$) & {$\alpha_{\mathrm{col}}^*$ ($\kappa\!=\!0$)} & $(c_1^*, \beta^*)$ & {Gain (\%)} & {$\alpha_{\mathrm{tot}}^*$ ($\kappa\!=\!1$)} & $(c_1^*, \beta^*)$ & {Gain (\%)} \\",
        r"\midrule",
    ]
    for name, rc, rt, bc, bt, is_b1, gc_ov, gt_ov, t_mark in rows:
        if is_b1:
            p_c = r"$(\sqrt{2/3},\,1.0)$"
            p_t = r"$(\sqrt{2/3},\,1.0)$"
        elif rc["se_alpha_col"] == 0.0:
            p_c = rf"$({rc['c1']:.4f},\,{rc['beta']:.4f})$"
            p_t = rf"$({rt['c1']:.4f},\,{rt['beta']:.4f})$"
        else:
            p_c = rf"$({rc['c1']:.2f},\,{rc['beta']:.1f})$"
            p_t = rf"$({rt['c1']:.2f},\,{rt['beta']:.1f})$"
        vc = fmt_val(rc, "alpha_col", "se_alpha_col", bold=bc)
        vt = fmt_val(rt, "alpha_tot", "se_alpha_tot", bold=bt, mark=t_mark)
        gc = fmt_gain(rc["alpha_col"], ref_c, gc_ov)
        gt = fmt_gain(rt["alpha_tot"], ref_t, gt_ov)
        lines.append(f"{name} & {vc} & {p_c} & {gc} & {vt} & {p_t} & {gt} \\\\")
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_discipline_optima.tex", "\n".join(lines))


def make_tab_golden_census(theory: dict, golden: dict) -> None:
    th_rows = theory["part4b_golden_check"]
    emp_lookup = {
        (r["mode"], r["N"], r["w"], round(r["c1"], 4), round(r["c2"], 4)): r
        for r in golden["exp_a_single_version"]
        if abs(r["c3"] - 20.0) < 1e-3
    }

    picks = [
        ("OW", 4194304, 256, 2.25, 10.0, r"\textbf{\code{OW}} (99)"),
        ("OW", 1048576, 128, 1.65, 8.5, r"\code{OW} (H\&G)"),
        ("KF", 1048576, 128, 2.25, 10.0, r"\code{KF}"),
        ("SFP", 1048576, 128, round(math.sqrt(2.0 / 3.0), 4), 1.0, r"\code{SFP} ($\beta\!=\!1$)"),
        ("SFP", 1048576, 128, 1.07, 2.2, r"\code{SFP} ($w\!=\!128$)"),
        ("SFP", 4194304, 256, 1.07, 2.2, r"\textbf{\code{SFP}} ($w\!=\!256$)"),
        ("SFP", 1048576, 128, 2.25, 2.85, r"\code{SFP} (BT)"),
        ("FIFO", 4194304, 256, 1.25, 5.0, r"\textbf{\code{FIFO}} (H\&G)"),
        ("FIFO", 1048576, 128, 2.5, 8.0, r"\code{FIFO} (BT)"),
    ]
    th_lookup = {
        (r["mode"], r["N"], r["w"], round(r["c1"], 4), round(r["c2"], 4)): r
        for r in th_rows
    }

    # Drop redundant alpha_tot Th column (covered in Table 4), include SE on Emp alpha_collect,
    # use consistent parenthetical SE notation and decimal alignment via siunitx.
    lines = [
        r"\begin{tabular}{@{}ll S[table-format=1.3(2)] S[table-format=1.4] S[table-format=1.3(2)] S[table-format=1.4(2)] S[table-format=+1.2] S[table-format=1.3(2),table-space-text-post=\textsuperscript{*}] S[table-format=1.4(2)]@{}}",
        r"\toprule",
        r" & & \multicolumn{2}{c}{$\mathrm{tot}/w$} & \multicolumn{3}{c}{$\mathrm{dist}/w$} & \multicolumn{2}{c}{$\alpha_{\mathrm{collect}}$} \\",
        r"\cmidrule(lr){3-4}\cmidrule(lr){5-7}\cmidrule(l){8-9}",
        r"Disc. & $(N/w;\,c_1,\beta)$ & {Emp} & {Th} & {Emp} & {Th} & {$\Delta$ (\%)} & {Emp} & {Th} \\",
        r"\midrule",
    ]
    for mode, N, w, c1k, c2k, label in picks:
        t = th_lookup[(mode, N, w, c1k, c2k)]
        e = emp_lookup[(mode, N, w, c1k, c2k)]
        exp2 = int(round(math.log2(N)))
        c1_str = r"\sqrt{2/3}" if abs(t["c1"] - math.sqrt(2.0 / 3.0)) < 1e-3 else f"{t['c1']:.2f}"
        param_str = rf"$2^{{{exp2}}}/{w}$ (${c1_str},{t['c2']:g}$)"
        rel = 100.0 * (t["emp_dist_w"] / t["th_dist_w"] - 1.0)
        th_d = (
            f"{t['th_dist_w']:.4f}"
            if t["th_se_dist_w"] == 0.0
            else f"{t['th_dist_w']:.4f} +- {t['th_se_dist_w']:.4f}"
        )
        th_ac = (
            f"{t['th_ac']:.4f}"
            if t["th_se_ac"] == 0.0
            else f"{t['th_ac']:.4f} +- {t['th_se_ac']:.4f}"
        )
        star = r"\textsuperscript{*}" if (mode == "SFP" and w == 128 and t["c1"] < 1.5) else ""
        lines.append(
            f"{label} & {param_str} & "
            f"{e['tot_col_w']:.3f} +- {e['se_tot_col_w']:.3f} & {t['th_tot_w']:.4f} & "
            f"{e['dist_col_w']:.3f} +- {e['se_dist_col_w']:.3f} & {th_d} & {rel:+.2f} & "
            f"{e['alpha_collect']:.3f} +- {e['se_alpha_collect']:.3f}{star} & {th_ac} \\\\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_golden_census.tex", "\n".join(lines))


def make_tab_e2e_cutoff(theory: dict, golden: dict) -> None:
    rows = theory["part4b_golden_e2e_check"]
    e2e_lookup = {
        (r["mode"], round(r["c1"], 2), round(r["c2"], 2), round(r["c3"], 1)): r
        for r in golden["exp_b_end_to_end"]
    }

    labels = {
        ("OW", 2.25, 10.0, 20.0): r"\code{OW} (99)",
        ("OW", 1.65, 8.5, 20.0): r"\code{OW} (H\&G)",
        ("KF", 2.25, 10.0, 20.0): r"\code{KF}",
        ("SFP", 1.07, 2.2, 20.0): r"\code{SFP} (leg.)",
        ("FIFO", 1.25, 5.0, 20.0): r"\code{FIFO} (leg.)",
        ("FIFO", 2.5, 8.0, 20.0): r"\code{FIFO} (BT)",
        ("SFP", 1.07, 2.2, 4.5): r"\textbf{\code{SFP}} (opt.)",
        ("FIFO", 1.15, 4.0, 5.0): r"\textbf{\code{FIFO}} (opt.)",
    }

    lines = [
        r"\begin{tabular}{@{}lc S[table-format=3.0] S[table-format=1.3(2)] S[table-format=1.4(2)] S[table-format=1.3(3)] S[table-format=1.4(2)] S[table-format=1.3(3)] S[table-format=1.4(2)]@{}}",
        r"\toprule",
        r"Disc. & $(c_1,\beta,c_3)$ & {$n$} & {Emp $vw/N$} & {Th $vw/N$} & {Emp $\alpha_{\mathrm{c}}$} & {Th $\alpha_{\mathrm{c}}$} & {Emp $\alpha_{\mathrm{t}}$} & {Th $\alpha_{\mathrm{t}}$} \\",
        r"\midrule",
    ]
    for r in rows:
        key = (r["mode"], round(r["c1"], 2), round(r["c2"], 2), round(r["c3"], 1))
        name = labels[key]
        raw = e2e_lookup[key]
        se_vw = raw["se_versions"] * raw["w"] / raw["N"]
        is_opt = r["c3"] < 10.0
        c3_fmt = rf"\mathbf{{{r['c3']:.1f}}}" if is_opt else f"{r['c3']:.1f}"
        params = rf"$({r['c1']:.2f},{r['c2']:g},{c3_fmt})$"
        th_v = (
            f"{r['th_vers_w_over_N']:.4f}"
            if r["th_se_vers_w_over_N"] == 0.0
            else f"{r['th_vers_w_over_N']:.4f} +- {r['th_se_vers_w_over_N']:.4f}"
        )
        th_ac = (
            f"{r['th_ac']:.4f}"
            if r["th_se_ac"] == 0.0
            else f"{r['th_ac']:.4f} +- {r['th_se_ac']:.4f}"
        )
        th_at = (
            f"{r['th_at']:.4f}"
            if r["th_se_at"] == 0.0
            else f"{r['th_at']:.4f} +- {r['th_se_at']:.4f}"
        )
        emp_ac = f"{r['emp_ac']:.3f} +- {r['se_emp_ac']:.3f}"
        if is_opt:
            emp_ac = r"\bfseries " + emp_ac
        emp_at = f"{r['emp_at']:.3f} +- {r['se_emp_at']:.3f}"
        emp_vw = f"{r['emp_vers_w_over_N']:.3f} +- {se_vw:.3f}"
        lines.append(
            f"{name} & {params} & {r['n_runs']} & {emp_vw} & {th_v} & "
            f"{emp_ac} & {th_ac} & {emp_at} & {th_at} \\\\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_e2e_cutoff.tex", "\n".join(lines))


def make_tab_theorem_map() -> None:
    def count_loc(rel_paths: list[str]) -> int:
        total = 0
        for p in rel_paths:
            with open(REPO_DIR / p, "r", encoding="utf-8") as fh:
                total += sum(1 for _ in fh)
        return total

    def count_sorries_in_code(rel_path: str) -> int:
        text = (REPO_DIR / rel_path).read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        return len(re.findall(r"\bsorry\b", text))

    specs = [
        (
            r"\Cref{thm:cayley-abel}",
            r"M1",
            r"Classical comb.",
            r"\leanref{cayley\_forest\_and\_\allowbreak abel\_identities}",
            r"\leanmod{M1/CayleyForest}",
            ["VowParallelCollision/M1/CayleyForest.lean"],
        ),
        (
            r"\Cref{thm:dp-trees-sym}",
            r"M1",
            r"Finite-$N$ RFM",
            r"\leanref{dp\_ancestor\_tree\_exact\_\allowbreak laws\_and\_symmetry}",
            r"\leanmod{M1/\{DPAncestorTrees, Symmetry\}}",
            [
                "VowParallelCollision/M1/DPAncestorTrees.lean",
                "VowParallelCollision/M1/Symmetry.lean",
                "VowParallelCollision/M1_CayleyForestAndSymmetry.lean",
            ],
        ),
        (
            r"\Cref{thm:cycle-trapping}",
            r"M2",
            r"RFM + continuum",
            r"\leanref{non\_dp\_cycle\_trapping\_\allowbreak exact\_and\_phase\_transition}",
            r"\leanmod{M2/CycleTrapping\{Exact, Phase\}}",
            [
                "VowParallelCollision/M2/CycleTrappingExact.lean",
                "VowParallelCollision/M2/CycleTrappingPhase.lean",
            ],
        ),
        (
            r"\Cref{thm:parallel-cubic}",
            r"M2",
            r"RFM + hazard",
            r"\leanref{parallel\_single\_dp\_hazard\_\allowbreak and\_cubic\_regime}",
            r"\leanmod{M2/\{ParallelDPBounds, HazardCubicRegime\}}",
            [
                "VowParallelCollision/M2/ParallelDPBounds.lean",
                "VowParallelCollision/M2/HazardCubicRegime.lean",
                "VowParallelCollision/M2_SingleDPAndCubicRegime.lean",
            ],
        ),
        (
            r"\Cref{thm:sfp-finite}",
            r"M3",
            r"Finite-$N$ RFM",
            r"\leanref{finite\_N\_golden\_sfp\_\allowbreak rigorous\_bounds}",
            r"\leanmod{M3/\{CondTrailWork, GoldenSFPLowerBound, JointTreeStirling\}}",
            [
                "VowParallelCollision/M3/CondTrailWork.lean",
                "VowParallelCollision/M3/GoldenSFPLowerBound.lean",
                "VowParallelCollision/M3/JointTreeStirling.lean",
            ],
        ),
        (
            r"\Cref{thm:sfp-continuum}",
            r"M3",
            r"Bridge + exact",
            r"\leanref{sfp\_continuum\_closed\_form\_\allowbreak and\_algebraic\_optima}",
            r"\leanmod{M3/\{SFPContinuumLimit, AlgebraicOptima\}}",
            [
                "VowParallelCollision/M3/SFPContinuumLimit.lean",
                "VowParallelCollision/M3/AlgebraicOptima.lean",
                "VowParallelCollision/M3_GoldenSFPBoundsAndOptima.lean",
            ],
        ),
        (
            r"\Cref{thm:ig-traffic}",
            r"M4",
            r"Branching / IG",
            r"\leanref{borel\_inverse\_gaussian\_\allowbreak slot\_traffic\_and\_chi2\_tside}",
            r"\leanmod{M4/BorelAndIGTraffic}",
            ["VowParallelCollision/M4/BorelAndIGTraffic.lean"],
        ),
        (
            r"\Cref{thm:ow-kf-ctmc}",
            r"M4",
            r"3-state CTMC",
            r"\leanref{overwrite\_vs\_keepfirst\_\allowbreak dominance\_and\_\allowbreak jensen\_amplification}",
            r"\leanmod{M4/OverwriteCTMC}",
            ["VowParallelCollision/M4/OverwriteCTMC.lean"],
        ),
        (
            r"\Cref{thm:ow-finite-poly}",
            r"M4",
            r"RFM + transfer",
            r"\leanref{finite\_N\_vow\_overwrite\_\allowbreak and\_poly\_trail\_equiv}",
            r"\leanmod{M4/\{LiteralVOWOverwrite, PolyTrailEquiv\}}",
            [
                "VowParallelCollision/M4/LiteralVOWOverwrite.lean",
                "VowParallelCollision/M4/PolyTrailEquiv.lean",
                "VowParallelCollision/M4_InverseGaussianAndLiteralVOW.lean",
            ],
        ),
    ]

    shared_files = [
        "Challenge.lean",
        "Solution.lean",
        "VowParallelCollision/Defs.lean",
    ]
    all_proof_export_files = [
        p for s in specs for p in s[5]
    ] + ["Solution.lean", "VowParallelCollision/Defs.lean"]
    n_total_modules = len(all_proof_export_files) + 1  # plus Challenge.lean
    n_proof_modules = len(all_proof_export_files)
    n_sorries_proof = sum(count_sorries_in_code(p) for p in all_proof_export_files)
    assert n_sorries_proof == 0, f"Unexpected sorry in proof/export modules: {n_sorries_proof}"

    shared_loc = count_loc(shared_files)
    total_loc = shared_loc + sum(count_loc(s[5]) for s in specs)

    lines = [
        r"\begin{tabular}{@{} >{\raggedright\arraybackslash}p{1.65cm} c >{\raggedright\arraybackslash}p{1.90cm} >{\raggedright\arraybackslash}p{4.30cm} >{\raggedright\arraybackslash}p{3.95cm} r @{}}",
        r"\toprule",
        r"Paper & MS & Scope layer & Lean declaration (\leanref{VowParallelCollision.*}) & Proof modules & LOC \\",
        r"\midrule",
    ]
    for paper_ref, ms, scope, decl, mods, files in specs:
        loc = count_loc(files)
        lines.append(f"{paper_ref} & {ms} & {scope} & {decl} & {mods} & {loc:,} \\\\")
    lines.append(r"\midrule")
    lines.append(
        rf"\multicolumn{{5}}{{@{{}}l}}{{Shared spec, definitions, and export (\leanmod{{Challenge}}, \leanmod{{Defs}}, \leanmod{{Solution}})}} & {shared_loc:,} \\"
    )
    lines.append(
        rf"\multicolumn{{5}}{{@{{}}l}}{{\textbf{{Total across all {n_total_modules} Lean~4 modules}} ({n_sorries_proof} \code{{sorry}} in {n_proof_modules} proof/export modules)}} & \textbf{{{total_loc:,}}} \\"
    )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_theorem_map.tex", "\n".join(lines))


def main() -> None:
    set_style()
    single = json.loads((SCRIPTS_DIR / "vow_single_dp_results.json").read_text(encoding="utf-8"))
    golden = json.loads((SCRIPTS_DIR / "vow_golden_results.json").read_text(encoding="utf-8"))
    theory = json.loads((SCRIPTS_DIR / "vow_theory_check_results.json").read_text(encoding="utf-8"))

    make_fig_trapping_cubic(theory)
    make_fig_ig_slot_traffic(theory)
    make_fig_discipline_tradeoff(theory, golden)

    make_tab_exact_identities(theory)
    make_tab_single_dp(single, theory)
    make_tab_vow_comparison(theory, golden)
    make_tab_discipline_optima(theory)
    make_tab_golden_census(theory, golden)
    make_tab_e2e_cutoff(theory, golden)
    make_tab_theorem_map()
    print("All figures and tables generated successfully.")


if __name__ == "__main__":
    main()
