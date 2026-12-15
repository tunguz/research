"""Draw the zero comparison and check the sign regions on every sampled point."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

here = Path(__file__).resolve().parent


def rows(name):
    with (here / name).open() as handle:
        return [{k: float(v) if v else np.nan for k, v in row.items()}
                for row in csv.DictReader(handle)]


def draw():
    curves = rows("curves.csv")
    cross = rows("intersection.csv")[-1]
    grid = rows("grid.csv")
    roots = {r["tau"]: r for r in curves}
    for row in grid:
        r = roots[row["tau"]]
        assert (row["new2"] > 0) == (row["a"] > r["new_zero"])
        assert (row["kerr2"] > 0) == (row["a"] < r["kerr_zero"])
        assert (row["area_ratio_minus_one"] > 0) == (row["a"] < r["equal_area"])
    curves.insert(0, dict(tau=0, kerr_zero=181543/31302180,
                          new_zero=1033847/31302180, equal_area=40513/2086812))
    x, n, k, area = [np.array([r[key] for r in curves]) for key in
                     ("tau", "new_zero", "kerr_zero", "equal_area")]
    assert np.all(k < area) and np.all(area < n)
    low = min(r["a"] for r in grid)
    high = max(r["a"] for r in grid)
    ink, teal, ochre, muted = "#193042", "#006B62", "#934020", "#5A6978"
    plt.rcParams.update({"font.size": 11, "text.color": ink, "axes.labelcolor": ink,
                         "xtick.color": muted, "ytick.color": muted, "axes.edgecolor": muted,
                         "font.family": "DejaVu Sans"})
    fig = plt.figure(figsize=(10, 6.2))
    ax = fig.add_axes([.109, .21, .85, .61])
    fig.text(.055, .926, "The small mode at matched spins", fontsize=19, weight="bold")
    fig.text(.055, .867, r"First bifurcation  ·  $n=0$  ·  $U(1)^2$-invariant sector  ·  signs relative to zero", fontsize=12, color=muted)
    ax.set(xlim=(0, x.max()), ylim=(low, high),
           xlabel=r"Horizon amplitude  $\tau$", ylabel=r"Slope  $a=G'(0)/\tau$")
    ax.set_yticks(np.arange(-5, 36, 5)*.001)
    ax.fill_between(x, low, k, color="#FDE5D2")
    ax.fill_between(x, k, n, color="#F0F3F6")
    ax.fill_between(x, n, high, color="#BFEDE0")
    ax.plot(x, n, color=teal, lw=1.9)
    ax.plot(x, k, color=ochre, lw=1.9)
    ax.plot(x, area, color=muted, ls=(0, (4, 3)), lw=1.3)
    ax.text(.12, .0005, "Non-Kerr −    Kerr +", color=ochre, weight="bold", va="center")
    ax.text(.12, .012, "Both negative", weight="bold", va="center")
    ax.text(.12, .021, "Equal area", color=muted, size=10)
    ax.text(.12, .0262, "Non-Kerr has less area above the dashed line", color=muted, size=10)
    ax.text(1.31, .0334, "Non-Kerr +    Kerr −", color=teal, weight="bold", va="center")
    bad = [r for r in grid if r["new1"] < -.25]
    ax.scatter([r["tau"] for r in bad], [r["a"] for r in bad], marker="x",
               s=17, lw=1.1, clip_on=False, color="#97345F", zorder=4)
    ax.plot(cross["tau"], cross["a"], marker="o", markeredgecolor="white",
            color="#97345F", markersize=7)
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(length=4, labelsize=10)
    fig.text(.055, .075, r"×   A different non-Kerr mode falls below $-1/4$ at these samples.  ●   It meets the bound on the upper zero curve.", color="#862752", size=10)
    fig.text(.055, .03, f"Curves interpolate numerical roots. The left edge shows analytic limiting slopes. All {len(grid)} grid comparisons agree.", size=10, color=muted)
    fig.savefig(here/"map.png", dpi=160)
    plt.close(fig)
    print(f"{len(grid)} signs and areas checked, {len(bad)} lower-mode flags")


if __name__ == "__main__":
    draw()
