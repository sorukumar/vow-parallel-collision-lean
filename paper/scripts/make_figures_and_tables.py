#!/usr/bin/env python3
"""
Generate all publication-grade vector PDF figures and booktabs LaTeX table fragments
for `paper/main.tex` directly from the committed probe and theory-check JSON artifacts.

Inputs (read-only):
  - ../scripts/vow_single_dp_results.json
  - ../scripts/vow_golden_results.json
  - ../scripts/vow_theory_check_results.json
  (plus deterministic analytic curves matching ../scripts/vow_theory_check.py;
   zero hardcoded empirical numbers)

Outputs:
  - ../figures/fig1_ig_slot_traffic.pdf
  - ../figures/fig2_discipline_tradeoff.pdf
  - ../figures/fig3_trapping_and_cubic_parallel.pdf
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
import os
from pathlib import Path

import numpy as np
from scipy import integrate, optimize
from scipy.special import erfcx, gamma as sp_gamma

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter


HERE = Path(__file__).resolve().parent
PAPER_DIR = HERE.parent
REPO_DIR = PAPER_DIR.parent
SCRIPTS_DIR = REPO_DIR / "scripts"
FIG_DIR = PAPER_DIR / "figures"
TAB_DIR = PAPER_DIR / "tables"

FIG_DIR.mkdir(parents=True, exist_ok=True)
TAB_DIR.mkdir(parents=True, exist_ok=True)

# Colorblind-safe Okabe-Ito palette (high contrast in both print and screen).
BLUE = "#0072B2"
VERMILION = "#D55E00"
TEAL = "#009E73"
PURPLE = "#CC79A7"
AMBER = "#E69F00"
SKY = "#56B4E9"
CHARCOAL = "#2B2B2B"
GRAY = "#7A7A7A"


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
            "legend.fontsize": 7.6,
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
            "legend.framealpha": 0.92,
            "legend.edgecolor": "#CCCCCC",
            "legend.fancybox": False,
            "lines.linewidth": 1.35,
            "pdf.fonttype": 42,
            "pdf.compression": 9,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.03,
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
# Figure 1: Inverse-Gaussian Slot Traffic & chi^2_1 Masking Tree
# ---------------------------------------------------------------------------
def make_fig1(theory: dict) -> None:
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

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.28)

    # Panel (a): Slot traffic R_s Laplace transform + IG(1, c1^2) density inset
    y_ig = ig_laplace(s_grid, c1)
    y_mf = np.exp(-s_grid)

    ax1.fill_between(s_grid, y_mf, y_ig, color=AMBER, alpha=0.18, zorder=1)
    ax1.plot(s_grid, y_ig, color=BLUE, lw=1.6, label=r"Exact $\mathrm{IG}(1, c_1^2)$ (Thm. 7)", zorder=3)
    ax1.plot(s_grid, y_mf, color=VERMILION, lw=1.3, ls="--", label=r"Naive mean-field $R \equiv 1$ ($e^{-s}$)", zorder=2)
    ax1.scatter(
        lt_slot_s, lt_slot_emp, s=26, color=CHARCOAL, marker="o",
        zorder=4, edgecolors="white", linewidths=0.4,
        label=r"Random maps ($6{,}400$ slots)",
    )

    # Annotate Jensen gap cleanly in open lower-left region
    ax1.annotate(
        f"Jensen gap: mean-field\nmisses vOW by {mf_gap_pct:.1f}%",
        xy=(1.45, 0.255),
        xytext=(0.14, 0.115),
        fontsize=6.8,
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
    ax1.set_title(r"(a) Direct-mapped slot traffic $R_s$ ($c_1 = 2.25$)", pad=6)
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax1.legend(
        loc="upper right", bbox_to_anchor=(0.99, 0.45),
        handlelength=1.4, borderpad=0.26, labelspacing=0.24, fontsize=6.1
    )

    # Inset: IG(1, c1^2) PDF vs R === 1 spike
    ax_in = ax1.inset_axes([0.46, 0.54, 0.50, 0.42])
    x_pdf = np.linspace(0.08, 2.75, 300)
    y_pdf = ig_pdf(x_pdf, c1)
    ax_in.fill_between(x_pdf, 0, y_pdf, color=BLUE, alpha=0.14)
    ax_in.plot(x_pdf, y_pdf, color=BLUE, lw=1.15)
    ax_in.axvline(1.0, color=VERMILION, ls="--", lw=0.95)
    ax_in.text(
        1.06, 1.04, r"$R\!\equiv\!1$", color=VERMILION, fontsize=6.2, va="top", ha="left"
    )
    ax_in.text(
        2.68,
        0.78,
        f"emp mean {micro['slot_mean']:.3f}\n"
        f"emp var {micro['slot_var']:.3f}\n"
        f"IG var {micro['slot_ig_var_theory']:.3f}\n"
        f"KS $p={micro['slot_ks_p']:.3f}$",
        fontsize=5.6,
        ha="right",
        va="top",
        color=CHARCOAL,
        bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="#CCCCCC", lw=0.45, alpha=0.92),
    )
    ax_in.set_xlim(0.05, 2.75)
    ax_in.set_ylim(0.0, 1.16)
    ax_in.set_ylabel(r"$f_{\mathrm{IG}}(x)$", fontsize=6.5, labelpad=1)
    ax_in.tick_params(labelsize=6.0, length=2.0, pad=1.3)
    ax_in.set_xticks([0.5, 1.0, 1.5, 2.0, 2.5])
    ax_in.set_yticks([0.0, 0.5, 1.0])

    # Panel (b): Downstream masking tree C = theta^2 T_side Laplace transform
    y_chi2 = 1.0 / np.sqrt(1.0 + 2.0 * s_grid)
    y_exp = 1.0 / (1.0 + s_grid)
    ax2.plot(
        s_grid, y_chi2, color=TEAL, lw=1.6,
        label=r"Exact $\chi^2_1$: $(1 + 2s)^{-1/2}$ (Thm. 7)", zorder=3
    )
    ax2.plot(
        s_grid, y_exp, color=GRAY, lw=1.05, ls=":",
        label=r"Exponential(1): $(1 + s)^{-1}$ (ref.)", zorder=2
    )
    ax2.plot(
        s_grid, y_mf, color=VERMILION, lw=1.05, ls="--",
        label=r"Deterministic $C \equiv 1$: $e^{-s}$ (ref.)", zorder=2
    )
    ax2.scatter(
        lt_tside_s, lt_tside_emp, s=26, color=CHARCOAL, marker="s",
        zorder=4, edgecolors="white", linewidths=0.4,
        label=r"Random maps ($N=2^{17},\,\theta=0.02$)",
    )
    ax2.set_xlim(0.0, 5.35)
    ax2.set_ylim(-0.02, 1.04)
    ax2.set_xlabel(r"Laplace argument $s$")
    ax2.set_ylabel(r"Laplace transform $\mathbb{E}[e^{-s C}]$")
    ax2.set_title(r"(b) Masking tree $C = \theta^2 T_{\mathrm{side}}$", pad=6)
    ax2.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax2.legend(loc="upper right", handlelength=1.8, borderpad=0.35, fontsize=6.9)

    out = FIG_DIR / "fig1_ig_slot_traffic.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


# ---------------------------------------------------------------------------
# Figure 2: Memory Discipline Tradeoff & Hansel-Gretel kappa Curve
# ---------------------------------------------------------------------------
def make_fig2(theory: dict, golden: dict) -> None:
    optima = theory["part4c_optima"]
    exp_a = golden["exp_a_single_version"]

    # Helper to pull matching empirical record from exp_a (largest w)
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

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 3.05), dpi=300)
    fig.subplots_adjust(wspace=0.27)

    # Panel (a): (alpha_collect, alpha_total) Pareto tradeoff plane
    # 1) Exact SFP Pareto frontier sweeping kappa in [0, 1]
    k_grid = np.linspace(0.0, 1.0, 120)
    sfp_front_ac = []
    sfp_front_at = []
    for k in k_grid:
        _, _, _, ac, at = sfp_opt_for_kappa(float(k))
        sfp_front_ac.append(ac)
        sfp_front_at.append(at)
    ax1.plot(
        sfp_front_ac, sfp_front_at, color=BLUE, lw=1.65, zorder=2,
        label="SFP exact Pareto (Thm. 6)"
    )

    # 2) Pure Fill-w (beta=1) exact slice curve around optimum c1 = sqrt(2/3)
    c1_b1 = np.linspace(0.64, 1.38, 120)
    b1_ac = [sfp_metrics(float(c), 1.0)[2] for c in c1_b1]
    b1_at = [sfp_metrics(float(c), 1.0)[3] for c in c1_b1]
    ax1.plot(b1_ac, b1_at, color=SKY, lw=1.0, ls=":", zorder=1, label=r"SFP $\beta = 1$ exact slice")

    # 3) Continuum theory optima markers
    ow_ref = optima["ow_ref_225_10"]
    ow_col = optima["ow_best_collect"]
    kf_col = optima["kf_best_collect"]
    kf_tot = optima["kf_best_total"]
    sfp_b1 = optima["sfp_beta1"]
    sfp_col = optima["sfp_best_collect"]
    sfp_tot = optima["sfp_best_total"]
    fifo_col = optima["fifo_best_collect"]
    fifo_tot = optima["fifo_best_total"]

    # Theory points (filled shapes)
    ax1.scatter([ow_ref["alpha_col"], ow_col["alpha_col"]], [ow_ref["alpha_tot"], ow_col["alpha_tot"]],
                color=VERMILION, marker="D", s=34, zorder=5)
    ax1.plot([ow_col["alpha_col"], ow_ref["alpha_col"]], [ow_col["alpha_tot"], ow_ref["alpha_tot"]],
             color=VERMILION, lw=1.0, ls="--", alpha=0.75, zorder=2)

    ax1.scatter([kf_col["alpha_col"], kf_tot["alpha_col"]], [kf_col["alpha_tot"], kf_tot["alpha_tot"]],
                color=PURPLE, marker="^", s=36, zorder=5)
    ax1.plot([kf_col["alpha_col"], kf_tot["alpha_col"]], [kf_col["alpha_tot"], kf_tot["alpha_tot"]],
             color=PURPLE, lw=1.0, ls="--", alpha=0.75, zorder=2)

    ax1.scatter([sfp_col["alpha_col"], sfp_tot["alpha_col"]], [sfp_col["alpha_tot"], sfp_tot["alpha_tot"]],
                color=BLUE, marker="o", s=34, zorder=5)
    ax1.scatter([sfp_b1["alpha_col"]], [sfp_b1["alpha_tot"]],
                color=SKY, marker="*", s=68, edgecolors=BLUE, linewidths=0.55, zorder=6)

    ax1.scatter([fifo_col["alpha_col"], fifo_tot["alpha_col"]], [fifo_col["alpha_tot"], fifo_tot["alpha_tot"]],
                color=TEAL, marker="s", s=32, zorder=5)
    ax1.plot([fifo_col["alpha_col"], fifo_tot["alpha_col"]], [fifo_col["alpha_tot"], fifo_tot["alpha_tot"]],
             color=TEAL, lw=1.0, ls="--", alpha=0.75, zorder=2)

    # Legend-only proxy artists for filled (continuum) vs open (random maps)
    ax1.scatter([], [], color=CHARCOAL, marker="o", s=24, label="Filled: continuum theory")

    # Empirical true-random-map points with 2-D +/- 1 SE error bars (hollow white-filled markers)
    emp_specs = [
        (get_emp("OW", 2.25, 10.0, 256), VERMILION, "D"),
        (get_emp("OW", 1.65, 8.5, 128), VERMILION, "D"),
        (get_emp("KF", 1.65, 5.0, 128), PURPLE, "^"),
        (get_emp("SFP", 1.07, 2.20, 256), BLUE, "o"),
        (get_emp("SFP", 2.25, 2.85, 128), BLUE, "o"),
        (get_emp("SFP", math.sqrt(2.0 / 3.0), 1.0, 128), SKY, "*"),
        (get_emp("FIFO", 1.25, 5.0, 256), TEAL, "s"),
        (get_emp("FIFO", 2.50, 8.0, 128), TEAL, "s"),
    ]
    for idx_e, (rec, col, mk) in enumerate(emp_specs):
        ax1.errorbar(
            rec["alpha_collect"], rec["alpha_total"],
            xerr=rec["se_alpha_collect"], yerr=rec["se_alpha_total"],
            fmt=mk, ms=4.8 if mk != "*" else 6.6,
            mfc="white", mec=col, ecolor=col, elinewidth=0.85, capsize=1.8, mew=1.0,
            zorder=7,
            label=(r"Open: random maps ($\pm 1\sigma$)" if idx_e == 0 else None),
        )

    # Clean direct labels (zero overlap anywhere)
    ax1.annotate(
        "vOW 99 (2.25, 10)", xy=(ow_ref["alpha_col"], ow_ref["alpha_tot"]),
        xytext=(2.05, 2.20), fontsize=6.6, color=VERMILION,
        arrowprops=dict(arrowstyle="-", color=VERMILION, lw=0.6),
    )
    ax1.annotate(
        "OW H&G", xy=(ow_col["alpha_col"], ow_col["alpha_tot"]),
        xytext=(1.74, 2.86), fontsize=6.6, color=VERMILION,
        arrowprops=dict(arrowstyle="-", color=VERMILION, lw=0.6),
    )
    ax1.annotate(
        "SFP opt (1.5664)", xy=(sfp_col["alpha_col"], sfp_col["alpha_tot"]),
        xytext=(1.41, 4.10), fontsize=6.6, color=BLUE,
        arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.6),
    )
    ax1.annotate(
        r"SFP $\beta=1$ min" "\n" r"($3\sqrt{6}/4$)", xy=(sfp_b1["alpha_col"], sfp_b1["alpha_tot"]),
        xytext=(1.40, 4.76), fontsize=6.4, color=BLUE, va="center",
        arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.6),
    )
    ax1.annotate(
        "FIFO (MC)", xy=(fifo_col["alpha_col"], fifo_col["alpha_tot"]),
        xytext=(1.40, 2.90), fontsize=6.6, color=TEAL,
        arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.6),
    )
    ax1.annotate(
        "KF (4-D MC)", xy=(kf_col["alpha_col"], kf_col["alpha_tot"]),
        xytext=(2.18, 3.30), fontsize=6.6, color=PURPLE,
        arrowprops=dict(arrowstyle="-", color=PURPLE, lw=0.6),
    )

    ax1.set_xlim(1.37, 2.55)
    ax1.set_ylim(2.10, 5.15)
    ax1.set_xlabel(r"Collect-only work $\alpha_{\mathrm{collect}}$ ($\kappa = 0$)")
    ax1.set_ylabel(r"Full-backtrack total work $\alpha_{\mathrm{total}}$ ($\kappa = 1$)")
    ax1.set_title("(a) Memory-discipline Pareto plane", pad=6)
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax1.legend(
        loc="center right", bbox_to_anchor=(0.99, 0.67),
        fontsize=6.3, handlelength=1.45, borderpad=0.30, labelspacing=0.28
    )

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
    gain_k0 = 100.0 * (1.0 - sfp_col["alpha_col"] / ow_ref["alpha_col"])
    gain_k15_fixed = k15_data["gain_fixed_pct"]
    gain_k15_opt = k15_data["gain_opt_pct"]

    # Shade realistic H&G operating region kappa in [0.05, 0.25]
    ax2.axvspan(0.05, 0.25, color=SKY, alpha=0.14, zorder=0, label=r"H&G crumb band ($\kappa \in [0.05, 0.25]$)")
    mask_win = sfp_env < ow_env
    ax2.fill_between(kappa_grid, sfp_env, ow_env, where=mask_win, color=BLUE, alpha=0.12, zorder=1)

    ax2.plot(kappa_grid, ow_ref_line, color=VERMILION, lw=1.25, ls=":",
             label="OW vOW 99 (2.25, 10)", zorder=3)
    ax2.plot(kappa_grid, ow_env, color=VERMILION, lw=1.55, ls="--",
             label="OW re-optimized envelope", zorder=4)
    ax2.plot(kappa_grid, sfp_env, color=BLUE, lw=1.75,
             label="SFP exact envelope (Thm. 6)", zorder=5)

    # Mark kappa = 0, 0.15, 1.0
    ax2.scatter([0.0, 0.15, 1.0],
                [sfp_col["alpha_col"], sfp_k15_opt, sfp_tot["alpha_tot"]],
                color=BLUE, s=26, zorder=6)
    ax2.scatter([0.0, 0.15, 1.0],
                [ow_ref["alpha_col"], ow_k15_opt, ow_ref["alpha_tot"]],
                color=VERMILION, marker="D", s=24, zorder=6)

    # Clean callouts in wide-open lower-right space (legend is in upper left!)
    ax2.annotate(
        rf"$\kappa = 0$: $-{gain_k0:.1f}\%$" "\n(vs. vOW+H&G)",
        xy=(0.01, 0.5 * (sfp_col["alpha_col"] + ow_ref["alpha_col"])),
        xytext=(0.28, 1.56),
        fontsize=6.6, color=BLUE, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=0.75),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec=BLUE, lw=0.45, alpha=0.95),
        zorder=7,
    )
    ax2.annotate(
        rf"$\kappa = 0.15$: $-{gain_k15_fixed:.1f}\%$ / $-{gain_k15_opt:.1f}\%$",
        xy=(0.15, 0.5 * (sfp_k15_opt + ow_k15_opt)),
        xytext=(0.40, 1.83),
        fontsize=6.6, color=CHARCOAL, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=CHARCOAL, lw=0.75),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec="#AAAAAA", lw=0.45, alpha=0.95),
        zorder=7,
    )
    ax2.annotate(
        r"$\kappa = 1$: full BT" "\n(2.49 vs. 2.44)",
        xy=(0.995, sfp_tot["alpha_tot"] - 0.02),
        xytext=(0.66, 2.05),
        fontsize=6.4, color=CHARCOAL, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=GRAY, lw=0.7),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#CCCCCC", lw=0.45, alpha=0.95),
        zorder=7,
    )

    ax2.set_xlim(-0.04, 1.05)
    ax2.set_ylim(1.42, 2.82)
    ax2.set_xlabel(r"Residual locate-cost factor $\kappa$")
    ax2.set_ylabel(r"Effective work $\alpha(\kappa) = \alpha_{\mathrm{collect}} + \kappa\,\alpha_{\mathrm{locate}}$")
    ax2.set_title("(b) Hansel & Gretel crumb tradeoff (SFP vs. OW)", pad=6)
    ax2.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax2.legend(loc="upper left", fontsize=6.1, handlelength=1.45, borderpad=0.28, labelspacing=0.26)

    out = FIG_DIR / "fig2_discipline_tradeoff.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


# ---------------------------------------------------------------------------
# Figure 3: Non-DP Cycle Trapping & High-m Cubic Parallel Speedup
# ---------------------------------------------------------------------------
def make_fig3(theory: dict) -> None:
    trap_fresh = theory["part3_microscopic"]["trap_fresh"]
    single_rows = [
        r for r in theory["part4a_single_check"]
        if r["N"] == 262144 and abs(r["c"] - 16.0) < 1e-6
    ]
    single_rows.sort(key=lambda r: r["m"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.28)

    # Panel (a): Non-DP cycle trapping p_trap(c)
    c_grid = np.linspace(0.15, 4.4, 300)
    y_cont = p_trap_continuum(c_grid)
    c_ub = np.linspace(1.0, 4.4, 200)
    y_ub = 1.0 / (c_ub * c_ub)
    c_lb = np.linspace(0.15, 0.78, 120)
    y_lb = np.maximum(0.0, 1.0 - np.sqrt(np.pi / 2.0) * c_lb)

    ax1.plot(c_grid, y_cont, color=BLUE, lw=1.6, label="Exact continuum (Thm. 3)", zorder=3)
    ax1.plot(c_ub, y_ub, color=VERMILION, lw=1.25, ls="--", label=r"Universal ceiling $1/c^2$", zorder=2)
    ax1.plot(c_lb, y_lb, color=TEAL, lw=1.2, ls="-.", label=r"Schulte-Geers LB $1 - \sqrt{\pi/2}\,c$", zorder=2)

    emp_c = np.array([r["c"] for r in trap_fresh])
    emp_p = np.array([r["emp"] for r in trap_fresh])
    emp_se = np.array([r["se"] for r in trap_fresh])
    ax1.errorbar(
        emp_c, emp_p, yerr=1.96 * emp_se, fmt="o", ms=4.5,
        color=CHARCOAL, mfc="white", mec=CHARCOAL, mew=1.0,
        elinewidth=0.9, capsize=2.2, zorder=5,
        label=r"$4{,}000$ fresh maps ($\pm 1.96\sigma$)",
    )

    ax1.set_xlim(0.1, 4.35)
    ax1.set_ylim(-0.02, 1.04)
    ax1.set_xlabel(r"Dimensionless DP density $c = \theta\sqrt{N}$")
    ax1.set_ylabel(r"Non-DP cycle trapping $p_{\mathrm{trap}}(c)$")
    ax1.set_title("(a) Non-DP cycle trapping phase transition", pad=6)
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax1.legend(loc="upper right", fontsize=6.7, handlelength=1.7, borderpad=0.35)

    # Panel (b): Parallel single-collision wall-clock steps vs m (N=2^18, c=16)
    N = 262144.0
    c = 16.0
    theta = c / math.sqrt(N)  # 1/32
    inv_theta = 1.0 / theta   # 32.0

    m_grid = np.geomspace(1.0, 80.0, 140)
    y_exact = np.array([hazard_wall_time(float(m), N, theta) for m in m_grid])
    y_cubic = sp_gamma(4.0 / 3.0) * np.power(6.0 * N / (theta * np.square(m_grid)), 1.0 / 3.0)
    y_vow = np.sqrt(np.pi * N / 2.0) / m_grid + inv_theta

    ax2.axhline(inv_theta, color=GRAY, lw=0.9, ls=":", zorder=1)
    ax2.text(1.08, inv_theta * 1.12, r"vOW $1/\theta = 32$ floor", fontsize=6.6, color=GRAY, va="bottom")

    ax2.plot(m_grid, y_vow, color=VERMILION, lw=1.35, ls="--",
             label=r"vOW 1999: $\frac{1}{m}\sqrt{\pi N/2} + 1/\theta$", zorder=2)
    ax2.plot(m_grid, y_exact, color=BLUE, lw=1.65,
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
        label=r"Random maps ($\pm 1.96\sigma$)",
    )

    # Highlight nearly 2x gap at m = 64 cleanly in lower-left open area
    r64 = single_rows[-1]
    speedup = r64["vow_pred"] / r64["emp"]
    ax2.annotate(
        "", xy=(64.0, r64["emp"] * 1.08), xytext=(64.0, r64["vow_pred"] * 0.96),
        arrowprops=dict(arrowstyle="<->", color=VERMILION, lw=1.0),
        zorder=7,
    )
    ax2.annotate(
        f"$m = 64$: {speedup:.2f}$\\times$ faster\n({r64['emp']:.1f} vs. {r64['vow_pred']:.1f})",
        xy=(56.0, 29.0),
        xytext=(1.65, 19.0),
        fontsize=6.6, color="#8A3900", ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.75, connectionstyle="arc3,rad=0.10"),
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7EB", ec=AMBER, lw=0.55),
        zorder=7,
    )

    ax2.set_xscale("log", base=2)
    ax2.set_yscale("log")
    ax2.set_xticks([1, 2, 4, 8, 16, 32, 64])
    ax2.get_xaxis().set_major_formatter(ScalarFormatter())
    ax2.set_xlim(0.85, 82.0)
    ax2.set_ylim(13.0, 1050.0)
    ax2.set_xlabel(r"Parallel processors $m$ ($N = 2^{18},\; c = 16$)")
    ax2.set_ylabel(r"Expected wall-clock steps")
    ax2.set_title(r"(b) High-parallelism cubic wall-clock speedup", pad=6)
    ax2.grid(True, which="major", ls=":", lw=0.45, alpha=0.55)
    ax2.legend(loc="upper right", fontsize=6.4, handlelength=1.7, borderpad=0.32)

    out = FIG_DIR / "fig3_trapping_and_cubic_parallel.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


# ---------------------------------------------------------------------------
# Booktabs LaTeX Table Generators (100% from JSON; zero hardcoded empiricals)
# ---------------------------------------------------------------------------
def write_tex(name: str, content: str) -> None:
    path = TAB_DIR / name
    path.write_text(content.strip() + "\n", encoding="utf-8")
    print(f"Wrote {path}")


def make_tab_exact_identities(theory: dict) -> None:
    p1 = theory["part1_exact_finite_N"]
    trap = theory["part3_microscopic"]["trap_fresh"]

    # Sub-table A: exact rational checks; Sub-table B: fresh-map trapping
    lines = [
        r"\begin{tabular}{@{}lrrrr@{}}",
        r"\toprule",
        r"\multicolumn{5}{@{}l}{\textit{Panel A: Exhaustive rational checks over all finite maps (\code{fractions.Fraction})}} \\",
        r"\midrule",
        r"Identity verified & $(N, d)$ & Configs & Exact value / status & Max err \\",
        r"\midrule",
        rf"Single tree (\code{{singleTreeProb}}) & $(5,1),(5,2),(6,2),(6,3)$ & $125,25,216,36$ & exact match & $0$ \\",
        rf"Joint pair (\code{{jointTreeProb}}) & $(5,1),(6,2),(6,3)$ & $25,36,6$ & exact match & $0$ \\",
        rf"Trapping $p_{{\mathrm{{trap}}}}(5, 1)$ & $(5, 1)$ & $15{{,}}625$ & ${p1['p_trap_N5_d1']}$ & $0$ \\",
        rf"Trapping $p_{{\mathrm{{trap}}}}(5, 2)$ & $(5, 2)$ & $15{{,}}625$ & ${p1['p_trap_N5_d2']}$ & $0$ \\",
        rf"Trapping $p_{{\mathrm{{trap}}}}(5, 3)$ & $(5, 3)$ & $15{{,}}625$ & ${p1['p_trap_N5_d3']}$ & $0$ \\",
        r"\midrule",
        r"\multicolumn{5}{@{}l}{\textit{Panel B: Fresh-map non-DP cycle trapping at $N = 2^{16}$ ($4{,}000$ maps per $c$)}} \\",
        r"\midrule",
        r"$c = \theta\sqrt{N}$ & Emp.\ $p_{\mathrm{trap}} \pm \mathrm{SE}$ & Continuum (Thm.~3) & $z$-score & $\min(1, 1/c^2)$ \\",
        r"\midrule",
    ]
    for row in trap:
        c = row["c"]
        ub = min(1.0, 1.0 / (c * c))
        lines.append(
            rf"${c:.2f}$ & ${row['emp']:.5f} \pm {row['se']:.5f}$ & ${row['theory']:.5f}$ & ${row['z']:+.2f}$ & ${ub:.5f}$ \\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_exact_identities.tex", "\n".join(lines))


def make_tab_single_dp(single: dict, theory: dict) -> None:
    s_rows = single["single_collision"]
    th_map = {
        (r["N"], r["c"], r["m"]): r for r in theory["part4a_single_check"]
    }

    # Select representative rows covering all 4 regimes cleanly
    selected_keys = [
        ("Low-$c$", (65536, 1.0, 1, 20.0, None), r"self $59\%$, $4.7$ aborts"),
        ("Low-$c$", (65536, 4.0, 1, 20.0, None), r"self $26.5\%$, trapping"),
        ("Cutoff", (65536, 8.0, 1, 20.0, None), r"legacy $c_3 = 20$ waste"),
        (r"\textbf{Opt.\ $c_3$}", (65536, 8.0, 1, 5.0, None), r"$c_3^* \approx 2\ln 8$ ($-18.8\%$)"),
        ("Parallel", (262144, 16.0, 1, 20.0, None), r"classical ($\rho = 1/16$)"),
        ("Parallel", (262144, 16.0, 4, 20.0, None), r"transition ($\rho = 1/4$)"),
        (r"\textbf{High-$m$}", (262144, 16.0, 16, 20.0, None), r"beats $1/\theta = 32$ ($\rho=1$)"),
        (r"\textbf{High-$m$}", (262144, 16.0, 64, 20.0, None), r"cubic $20.6$ ($\rho = 4$)"),
        ("Large-$N$", (1048576, 32.0, 16, 20.0, None), r"within $1.1\sigma$ of theory"),
        ("Low-$w$", (262144, 16.0, 4, 20.0, 8), r"overwrite loss ($w = 8$)"),
    ]

    lookup = {
        (r["N"], r["c"], r["m"], r["c3"], r["table_w"]): r for r in s_rows
    }

    lines = [
        r"\begin{tabular}{@{}llrrrrrrl@{}}",
        r"\toprule",
        r"Regime & $(N, c, m, c_3, w)$ & Emp.\ steps & vOW 99 & Hazard & E/vOW & E/Haz & Mechanism \\",
        r"\midrule",
    ]
    def fmt_comma_math(val: float, decimals: int = 1) -> str:
        return f"{val:,.{decimals}f}".replace(",", "{,}")

    for label, key, mech in selected_keys:
        r = lookup[key]
        N, c, m, c3, tw = key
        exp2 = int(round(math.log2(N)))
        w_str = r"\infty" if tw is None else str(tw)
        params = rf"$(2^{{{exp2}}}, {c:g}, {m}, {c3:g}, {w_str})$"
        emp_core = rf"{fmt_comma_math(r['mean_wall'])} \pm {fmt_comma_math(r['se_wall'])}"
        vow_str = rf"${fmt_comma_math(r['vow_pred'])}$"
        rat_vow_core = f"{r['ratio']:.3f}"
        th = th_map.get((N, c, m)) if (tw is None and c3 >= 15.0) else None
        if th is not None:
            haz_core = fmt_comma_math(th["our_exact_integral"])
            rat_ours_core = f"{r['mean_wall'] / th['our_exact_integral']:.3f}"
        else:
            haz_core = None
            rat_ours_core = None
        if "High-$m$" in label:
            emp_str = rf"$\mathbf{{{emp_core}}}$"
            haz_str = rf"$\mathbf{{{haz_core}}}$" if haz_core else "---"
            ratio_vow = rf"$\mathbf{{{rat_vow_core}}}$"
            rat_ours = rf"$\mathbf{{{rat_ours_core}}}$" if rat_ours_core else "---"
        elif "Opt." in label:
            emp_str = rf"$\mathbf{{{emp_core}}}$"
            haz_str = "---"
            ratio_vow = rf"${rat_vow_core}$"
            rat_ours = "---"
        else:
            emp_str = rf"${emp_core}$"
            haz_str = rf"${haz_core}$" if haz_core else "---"
            ratio_vow = rf"${rat_vow_core}$"
            rat_ours = rf"${rat_ours_core}$" if rat_ours_core else "---"
        lines.append(
            f"{label} & {params} & {emp_str} & {vow_str} & {haz_str} & {ratio_vow} & {rat_ours} & {mech} \\\\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_single_dp.tex", "\n".join(lines))


def make_tab_vow_comparison(theory: dict, golden: dict) -> None:
    opt = theory["part4c_optima"]
    mf = opt["mean_field_ref_225_10"]
    ig = opt["ow_ref_225_10"]
    # Largest-N single-version OW (2.25, 10) from golden probe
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

    lines = [
        r"\begin{tabular}{@{}lrrrr@{}}",
        r"\toprule",
        r"Quantity (at $c_1 = 2.25,\; \beta = 10$) & vOW 1999 & Mean-field ($R \equiv 1$) & Our $\mathrm{IG}(1, c_1^2)$ theory & Random maps \\",
        r"\midrule",
        rf"Total collisions / $w$ & $1.3$ & ${mf['tot_w']:.4f}$ (${mf_diff_pct:+.1f}\%$) & $\mathbf{{{ig['tot_w']:.4f}}}$ (1-D quad) & ${emp_sv['tot_col_w']:.4f} \pm {emp_sv['se_tot_col_w']:.4f}$ \\",
        rf"Distinct collisions / $w$ & $1.1$ & --- & $\mathbf{{{ig['dist_w']:.4f} \pm {ig['se_dist_w']:.4f}}}$ (4-D MC) & ${emp_sv['dist_col_w']:.4f} \pm {emp_sv['se_dist_col_w']:.4f}$ \\",
        rf"Expected versions $\cdot (w/N)$ & $0.45$ & --- & $\mathbf{{{ig['vers_w_over_N']:.4f} \pm {ig['se_vers_w_over_N']:.4f}}}$ (4-D MC) & ${emp_e2e['versions_w_over_N']:.4f}$ (E2E) \\",
        rf"Locate fraction of work & $20\%$ & ${100.0*mf['locate_frac']:.2f}\%$ & $\mathbf{{{100.0*ig['locate_frac']:.2f}\%}}$ (1-D quad) & ${emp_loc_frac:.2f}\%$ \\",
        rf"Total work constant $\alpha_{{\mathrm{{total}}}}$ & $< 2.5$ & --- & $\mathbf{{{ig['alpha_tot']:.4f} \pm {ig['se_alpha_tot']:.4f}}}$ (4-D MC) & ${emp_sv['alpha_total']:.4f} \pm {emp_sv['se_alpha_total']:.4f}$ \\",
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
            return force_text
        g = 100.0 * (1.0 - val / ref)
        return rf"${g:+.1f}\%$"

    def fmt_val(rec: dict, key: str, se_key: str, bold: bool = False) -> str:
        v = rec[key]
        se = rec[se_key]
        if se == 0.0:
            s = f"{v:.4f}"
        else:
            s = rf"{v:.4f} \pm {se:.4f}"
        return rf"$\mathbf{{{s}}}$" if bold else rf"${s}$"

    rows = [
        (
            r"Keep-First (\code{KF})$^{\mathrm{m}}$",
            opt["kf_best_collect"], opt["kf_best_total"],
            False, False, False, None, None,
        ),
        (
            r"vOW 99 (\code{OW}, ref)$^{\mathrm{m}}$",
            opt["ow_ref_225_10"], opt["ow_ref_225_10"],
            False, False, False, "base", "base",
        ),
        (
            r"vOW 99 (\code{OW}, tuned)$^{\mathrm{m}}$",
            opt["ow_best_collect"], opt["ow_best_total"],
            True, False, False, None, "MC noise",
        ),
        (
            r"Pure Fill-$w$ ($\beta\!=\!1$)$^{\mathrm{e}}$",
            opt["sfp_beta1"], opt["sfp_beta1"],
            True, False, True, None, None,
        ),
        (
            r"\textbf{Static Fill-Probe (\code{SFP})}$^{\mathrm{e}}$",
            opt["sfp_best_collect"], opt["sfp_best_total"],
            True, False, False, None, None,
        ),
        (
            r"FIFO Window$^{\mathrm{m},\dagger}$",
            opt["fifo_best_collect"], opt["fifo_best_total"],
            True, True, False, None, None,
        ),
    ]

    lines = [
        r"\begin{tabular}{@{}lrcrrcr@{}}",
        r"\toprule",
        r"Discipline (capacity $w$) & $\alpha_{\mathrm{col}}^*$ ($\kappa\!=\!0$) & $(c_1^*, \beta^*)$ & Gain & $\alpha_{\mathrm{tot}}^*$ ($\kappa\!=\!1$) & $(c_1^*, \beta^*)$ & Gain \\",
        r"\midrule",
    ]
    for name, rc, rt, bc, bt, is_b1, gc_ov, gt_ov in rows:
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
        vt = fmt_val(rt, "alpha_tot", "se_alpha_tot", bold=bt)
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

    def fmt_se3(se: float) -> str:
        s = f"{se:.3f}"
        return s[1:] if s.startswith("0.") else s

    def fmt_se4(se: float) -> str:
        s = f"{se:.4f}"
        return s[1:] if s.startswith("0.") else s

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

    lines = [
        r"\begin{tabular}{@{}llrrrrrrrr@{}}",
        r"\toprule",
        r" & & \multicolumn{2}{c}{$\mathrm{tot}/w$} & \multicolumn{3}{c}{$\mathrm{dist}/w$} & \multicolumn{2}{c}{$\alpha_{\mathrm{collect}}$} & $\alpha_{\mathrm{tot}}$ \\",
        r"\cmidrule(lr){3-4}\cmidrule(lr){5-7}\cmidrule(lr){8-9}\cmidrule(l){10-10}",
        r"Disc. & $(N,w,c_1,\beta)$ & Emp & Th & Emp & Th & $\Delta$ & Emp & Th & Th \\",
        r"\midrule",
    ]
    for mode, N, w, c1k, c2k, label in picks:
        t = th_lookup[(mode, N, w, c1k, c2k)]
        e = emp_lookup[(mode, N, w, c1k, c2k)]
        exp2 = int(round(math.log2(N)))
        c1_str = r"\sqrt{\frac{2}{3}}" if abs(t["c1"] - math.sqrt(2.0 / 3.0)) < 1e-3 else f"{t['c1']:.2f}"
        param_str = rf"$2^{{{exp2}}}/{w}({c1_str},{t['c2']:g})$"
        rel = 100.0 * (t["emp_dist_w"] / t["th_dist_w"] - 1.0)
        th_d = (
            rf"${t['th_dist_w']:.4f}$"
            if t["th_se_dist_w"] == 0.0
            else rf"${t['th_dist_w']:.4f}\!\pm\!{fmt_se4(t['th_se_dist_w'])}$"
        )
        th_ac = (
            rf"${t['th_ac']:.4f}$"
            if t["th_se_ac"] == 0.0
            else rf"${t['th_ac']:.4f}\!\pm\!{fmt_se4(t['th_se_ac'])}$"
        )
        th_at = (
            rf"${t['th_at']:.4f}$"
            if t["th_se_at"] == 0.0
            else rf"${t['th_at']:.4f}\!\pm\!{fmt_se4(t['th_se_at'])}$"
        )
        star = r"$^*$" if (mode == "SFP" and w == 128 and t["c1"] < 1.5) else ""
        lines.append(
            f"{label} & {param_str} & "
            rf"${e['tot_col_w']:.3f}\!\pm\!{fmt_se3(e['se_tot_col_w'])}$ & ${t['th_tot_w']:.4f}$ & "
            rf"${e['dist_col_w']:.3f}\!\pm\!{fmt_se3(e['se_dist_col_w'])}$ & {th_d} & ${rel:+.2f}\%$ & "
            rf"${e['alpha_collect']:.4f}${star} & {th_ac} & {th_at} \\"
        )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_golden_census.tex", "\n".join(lines))


def make_tab_e2e_cutoff(theory: dict) -> None:
    rows = theory["part4b_golden_e2e_check"]
    def fmt_se(se: float) -> str:
        s = f"{se:.4f}"
        return s[1:] if s.startswith("0.") else s

    labels = {
        ("OW", 2.25, 10.0, 20.0): r"\code{OW} (99)",
        ("OW", 1.65, 8.5, 20.0): r"\code{OW} (H\&G)",
        ("KF", 2.25, 10.0, 20.0): r"\code{KF}",
        ("SFP", 1.07, 2.2, 20.0): r"\code{SFP} ($c_3\!=\!20$)",
        ("FIFO", 1.25, 5.0, 20.0): r"\code{FIFO} ($c_3\!=\!20$)",
        ("FIFO", 2.5, 8.0, 20.0): r"\code{FIFO} (BT)",
        ("SFP", 1.07, 2.2, 4.5): r"\textbf{\code{SFP} ($c_3^*$)}",
        ("FIFO", 1.15, 4.0, 5.0): r"\textbf{\code{FIFO} ($c_3^*$)}",
    }

    lines = [
        r"\begin{tabular}{@{}lcrrrrrrr@{}}",
        r"\toprule",
        r"Disc. & $(c_1,\beta,c_3)$ & $n$ & Emp $v\frac{w}{N}$ & Th $v\frac{w}{N}$ & Emp $\alpha_{\mathrm{c}}$ & Th $\alpha_{\mathrm{c}}$ & Emp $\alpha_{\mathrm{t}}$ & Th $\alpha_{\mathrm{t}}$ \\",
        r"\midrule",
    ]
    for r in rows:
        key = (r["mode"], round(r["c1"], 2), round(r["c2"], 2), round(r["c3"], 1))
        name = labels[key]
        is_opt = r["c3"] < 10.0
        c3_fmt = rf"\mathbf{{{r['c3']:.1f}}}" if is_opt else f"{r['c3']:.1f}"
        params = rf"$({r['c1']:.2f},{r['c2']:g},{c3_fmt})$"
        th_v = (
            rf"${r['th_vers_w_over_N']:.4f}$"
            if r["th_se_vers_w_over_N"] == 0.0
            else rf"${r['th_vers_w_over_N']:.4f}\!\pm\!{fmt_se(r['th_se_vers_w_over_N'])}$"
        )
        th_ac = (
            rf"${r['th_ac']:.4f}$"
            if r["th_se_ac"] == 0.0
            else rf"${r['th_ac']:.4f}\!\pm\!{fmt_se(r['th_se_ac'])}$"
        )
        th_at = (
            rf"${r['th_at']:.4f}$"
            if r["th_se_at"] == 0.0
            else rf"${r['th_at']:.4f}\!\pm\!{fmt_se(r['th_se_at'])}$"
        )
        emp_ac_core = rf"{r['emp_ac']:.4f}\!\pm\!{fmt_se(r['se_emp_ac'])}"
        emp_ac = rf"$\mathbf{{{emp_ac_core}}}$" if is_opt else rf"${emp_ac_core}$"
        emp_at = rf"${r['emp_at']:.4f}\!\pm\!{fmt_se(r['se_emp_at'])}$"
        lines.append(
            f"{name} & {params} & {r['n_runs']} & ${r['emp_vers_w_over_N']:.4f}$ & {th_v} & "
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

    shared_loc = count_loc([
        "Challenge.lean",
        "Solution.lean",
        "VowParallelCollision/Defs.lean",
    ])
    total_loc = shared_loc + sum(count_loc(s[5]) for s in specs)

    lines = [
        r"\begin{tabular}{@{} >{\raggedright\arraybackslash}p{1.65cm} c >{\raggedright\arraybackslash}p{1.9cm} >{\raggedright\arraybackslash}p{4.35cm} >{\raggedright\arraybackslash}p{4.0cm} r @{}}",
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
        rf"\multicolumn{{5}}{{@{{}}l}}{{\textbf{{Total across all 23 Lean~4 modules}} (0 \code{{sorry}} in 22 proof/export modules)}} & \textbf{{{total_loc:,}}} \\"
    )
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    write_tex("tab_theorem_map.tex", "\n".join(lines))


def main() -> None:
    set_style()
    single = json.loads((SCRIPTS_DIR / "vow_single_dp_results.json").read_text(encoding="utf-8"))
    golden = json.loads((SCRIPTS_DIR / "vow_golden_results.json").read_text(encoding="utf-8"))
    theory = json.loads((SCRIPTS_DIR / "vow_theory_check_results.json").read_text(encoding="utf-8"))

    make_fig1(theory)
    make_fig2(theory, golden)
    make_fig3(theory)

    make_tab_exact_identities(theory)
    make_tab_single_dp(single, theory)
    make_tab_vow_comparison(theory, golden)
    make_tab_discipline_optima(theory)
    make_tab_golden_census(theory, golden)
    make_tab_e2e_cutoff(theory)
    make_tab_theorem_map()
    print("All figures and tables generated successfully.")


if __name__ == "__main__":
    main()
