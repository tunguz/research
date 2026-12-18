"""Draw the two-dimensional sufficient regions for the half-line inequality."""

from fractions import Fraction as Q
from math import log10
from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from halfline_interval import tiles


def angular(m):
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) * Q(729, 32)


def main():
    grid = tiles()
    bounds = {}
    for n, j in grid:
        bounds[n] = min(j, bounds.get(n, 32))
    assert set(grid) == {(i, j) for i, m in bounds.items() for j in range(m, 32)}
    strip = angular((1 + Q(18, 64) ** 4) / 3)
    ink, light, sea, blue = "#132E44", "#F1F4F5", "#00796B", "#305D9C"
    fig, (full, zoom) = plt.subplots(1, 2, figsize=(11.6, 4.8), width_ratios=(1.55, 1))
    fig.subplots_adjust(top=0.78, left=0.068, right=0.976, bottom=0.22, wspace=0.17)
    fig.text(
        0.045,
        0.902,
        "Where the half-line derivative is proved positive",
        size=17,
        weight="bold",
        color=ink,
    )
    fig.text(
        0.045,
        0.838,
        "Each shaded region covers both signs at every admissible point.",
        size=10.5,
        color=ink,
    )
    for ax, x, left, right in [
        (full, float, 0, 1),
        (zoom, lambda v: -log10(float(1 - v)), 2, 7),
    ]:
        ax.set_facecolor(light)
        ax.set_xlim(left, right)
        ax.set_ylim(0, 1)
        ax.set_yticks([0, 0.25, 0.5, 0.75, 1])
        ax.tick_params(axis="both", length=0, pad=7, labelsize=9, colors=ink)
        for edge in ax.spines.values():
            edge.set_visible(False)
        for n, j in bounds.items():
            a = x(angular(Q(n + 1, 256)))
            b = x(angular(Q(n, 256)))
            if b <= left or a >= right:
                continue
            ax.fill_between(
                [a, b],
                j / 32,
                1,
                color=sea,
                edgecolor="none",
                linewidth=0,
                antialiased=False,
            )
        ax.axvspan(x(strip), right, color=blue, ec="none")
        ax.grid(axis="y", which="major", color="white", alpha=0.46, linewidth=0.7)
    full.set_ylabel(r"Initial volume ratio  $t=g^2P/A$", fontsize=10, color=ink)
    full.xaxis.set_major_formatter(PercentFormatter(1, 0))
    full.set_xlabel(r"Angular constant  $K/K_{\max}$", color=ink, labelpad=8)
    full.text(
        0.44,
        0.675,
        "Interval proof",
        weight="bold",
        color="white",
        size=12,
        ha="center",
    )
    full.text(
        0.44,
        0.58,
        r"$t\geq 7/16$  over  $93.8\%$  of the range",
        color="white",
        size=10,
        ha="center",
    )
    full.text(0.5, 0.205, "Outside the shaded tests", color=ink, ha="center", size=11)
    zoom.set_yticklabels([])
    zoom.set_xticks(range(2, 8), [r"$10^{-%d}$" % i for i in range(2, 8)])
    zoom.set_xlabel(r"Gap to the upper limit  $1-K/K_{\max}$", color=ink, labelpad=8)
    zoom.text(
        5.48,
        0.61,
        "All initial\nvolumes",
        color="white",
        weight="bold",
        ha="center",
        va="center",
        size=11,
    )
    zoom.text(
        2.92,
        0.57,
        "Upper end\non a log scale",
        color=ink,
        ha="center",
        va="center",
        size=11,
    )
    zoom.annotate(
        r"$1.4724\times10^{-4}$",
        xy=(x(strip), 0.25),
        xytext=(2.89, 0.22),
        color=ink,
        ha="center",
        arrowprops=dict(arrowstyle="->", color=ink),
        size=10,
    )
    fig.text(
        0.045,
        0.041,
        "The chart shows the volume and angular bounds. The warp, curvature and jet bounds need a third coordinate.",
        color=ink,
        size=9.5,
    )
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=150, facecolor="white")


if __name__ == "__main__":
    main()
