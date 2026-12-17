"""Numerical probes of two finite curvature tests. Not interval certificates."""

import argparse
from collections import Counter
from functools import lru_cache
from math import exp, hypot, log, sqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from scipy.optimize import brentq

import bend_tail
import finite_tail
from core_graph import TABLE

table = np.array(
    [list(map(float, row.strip("{},").split(","))) for row in TABLE.splitlines()]
)


def resample(jobs):
    """Rebuild the floating-point seed grid via the original shooting solver."""
    from halfline_search import solve

    grid = [
        (m, c)
        for m in [
            0.3355,
            0.337,
            0.34,
            0.35,
            0.36,
            0.38,
            0.40,
            0.42,
            0.44,
            0.46,
            0.48,
            0.49,
        ]
        for c in np.arange(-0.50, 1, 0.01)
        if abs(c) > 1e-5
    ]
    lines = solve(grid, jobs).splitlines()
    x = np.array(
        [list(map(float, row.split())) for row in lines if len(row.split()) == 41]
    )
    m, c, _, g, p, d, t = x[:, :7].T
    s = x[:, 7:].reshape(-1, 2, 17)
    n = s[:, 1, 12:15].copy()
    n[:, 0] *= g / 2
    n /= np.sqrt((n**2).sum(axis=1))[:, None]
    mu = (n[:, 1] + 2 * (1 - g) * n[:, 2]) / np.sqrt(1 + 4 * (1 - g) ** 2)
    K = 2 * g * p * d
    S = 2 * (1 - g) * (p - g) - d
    i = (32 * g).astype(int)
    j = (16 * p).astype(int)
    a, b, f, h, k, l = table[np.clip(12 * i + j, 0, len(table) - 1)].T
    r = g - (i + 0.5) / 32
    y = p - (j + 0.5) / 16
    diff = d - (a + r * (b + h * r + k * y) + y * (f + l * y))
    ok = (
        (g > 0.0312)
        & (g < 0.3335)
        & (p > 0.248)
        & (p < 0.5)
        & (d > 0.134)
        & (d < 0.5)
        & (p - g > 0.029)
        & (g + d > 0.365)
        & (g + d < 0.532)
        & (g + p + d > 0.746)
        & (K > 1 / 140)
        & (m > (1 + (81 / 1024) ** 2) / 3)
        & (g * g * p < 7 / 128)
        & (S > -0.205)
        & (S < 0.268)
        & (diff > -5 / 8192)
        & (diff < 1 / 1024)
        & np.isfinite(mu)
    )
    print(
        "returned, in jet region, minimum mu in jet region",
        len(x),
        ok.sum(),
        mu[ok].min(),
    )
    data = np.array([m, c, g, p, d, S, diff, mu, t]).T
    dat = data[ok]
    tiles = {}
    for row in dat:
        tile = tuple((row[2:4] * [32, 16]).astype(int))
        if tile not in tiles or row[7] < tiles[tile][7]:
            tiles[tile] = row
    extra = [func(dat[:, i]) for func in (np.argmin, np.argmax) for i in range(8)]
    print("occupied tiles", len(tiles))
    return np.unique(np.vstack([list(tiles.values()), dat[extra]]), axis=0)[:, :5]


def sample(line, g, p, cut):
    D, dl, *extra = line
    k = 2 * g * p * D
    m = brentq(
        lambda m: 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) - k, 1 / 3, 0.5, xtol=2e-16
    )
    z = 3 * m - 1
    L0 = 2 * (1 - m)
    a = z * L0
    w = sqrt((6 - 8 * m) / z - 0.25)
    t = cut / L0
    xi = np.array(extra[:3])
    A = np.array(extra[3:]).reshape(6, 6)
    R, U, E, Rp, Up, Ep = A[:, 0]
    r = R / (a * t * t) - 1
    s = Rp / (a * t) - 2
    v = t * Ep
    e = E - log(m)
    u = U - log(m**3 * L0)
    h = hypot(w * e, v + e / 2)
    n = A[4, 1:4]
    norm = np.linalg.norm(n)
    angle = (n[1] + 2 * (1 - g) * n[2]) / sqrt(1 + 4 * (1 - g) ** 2) / norm
    kappa = -A[4, 5] / norm
    dlogK = np.array([0.5, 1 / p, 1 / D])
    dK = k * dlogK
    k1 = xi @ dK
    k2 = k * ((xi @ dlogK) ** 2 - (xi[1] / p) ** 2 - (xi[2] / D) ** 2)
    dm = -k1 / (8 * m * m * (1 - m) * (3 - 4 * m) * z)
    theta = 1.5 * dm / z
    da = 3 * dm / z - dm / (1 - m)
    N, Z, H, dN, dZ, dH = A[:, 4]
    j = hypot(w * (H - dm / m), t * dH + (H - dm / m) / 2)
    Rad = max(abs(N / (a * t * t) - (r + 1) * da), abs(dN / (a * t) - (s + 2) * da))
    B = bend_tail.budget(t, a, w, h, j, Rad, abs(theta), abs(k1))

    def pair(i, q):
        Y, X, B, J, K, M = A[:, i]
        return (
            [Y, J, X, K, B, R * M + Y * Ep + (2 * N * dH if i == 5 else 0), q],
            [0] * 7,
        )

    cs = [pair(i + 1, q) for i, q in enumerate(dK)]
    ky, normal, norms = bend_tail.signed_enclosure(
        B, t, a, abs(r), abs(v), cs, pair(5, k2)
    )
    ep = max(abs(r) * 1e4, abs(s) * 1e4, h * 1e6, abs(u) * 1e4)
    if not (
        ep <= 1
        and ky is not None
        and abs(Up * t) < 1e-8
        and float(ky[0]) <= kappa <= float(ky[1])
    ):
        raise ArithmeticError("late cut unresolved")
    return angle, kappa, *map(float, ky), ep, m


budget = lru_cache(None)(finite_tail.budget)


def canonical(row, mixed, xi):
    """Freeze m to transform the action data. See finite_tail and finite_probe."""
    f = mixed[-1]
    m, c, g, P, D = row[:5]
    z = 3 * m - 1
    d = sqrt(z)
    a = 3 * m / (4 - 2 * m)
    b = a * a / 6 + 1 / 8
    rho = 0.5 - a / 3
    L0 = 2 * (1 - m)
    r, U, E, rp, up, ep = f[:, 0]
    dr, du, de, drp, dup, dep = f[:, 1:4].copy()
    u = U - log(m**3 * L0)
    e = E - log(m) - rho * u
    L = exp(U - 3 * E)
    h = exp(-a * e + b * u) * sqrt(r / L)
    dh = h * (-a * (de - rho * du) + b * du + 0.5 * (dr / r - du + 3 * de))
    R = h / d * (0.5 * rp / r + 0.5 * (up - 3 * ep) + a * (ep - rho * up) - b * up)
    dR = R * dh / h + h / d * (
        0.5 * (drp / r - rp * dr / (r * r))
        + 0.5 * (dup - 3 * dep)
        + a * (dep - rho * dup)
        - b * dup
    )
    dp = (dh * up + h * dup) / (z * d)
    y = e / z
    dy = (de - rho * du) / z
    Z = h * (ep - rho * up) / z
    dZ = dh * Z / h + h * (dep - rho * dup) / z
    lam = 2 * g * P * D * np.array([0.5, 1 / P, 1 / D]) / (m**3 * L0**2 * z**2)
    S = lambda x, y: sqrt((6 - 8 * m) * x * x + y * y + d * R * x * y)
    s = S(y, Z)
    if not (0.8 <= R <= 1.25 and -0.30 <= u / z <= 0 and s <= 0.1):
        return None
    B = budget(
        next(h for h in (".001", ".005", ".01", ".025", ".05", ".10") if s <= float(h))
    )
    X = np.array([0.0, 1.0, 2 * (1 - g)])
    A = lambda x: float(B.linear(abs(dR @ x), S(dy @ x, dZ @ x), abs(lam @ x)))
    if dp @ X <= 0:
        raise ArithmeticError("Inspect nonpositive canonical slope")
    bound = A(X) / (dp @ X)
    upper = np.linalg.norm(abs(dp) + np.array([A(x) for x in np.eye(3)]))
    mu = (dp @ X - A(X)) / (upper * np.linalg.norm(X)) if bound < 1 else -1.0
    lower = np.linalg.norm(np.maximum(0, abs(dp) - np.array([A(x) for x in np.eye(3)])))
    r1, u1, e1, rp1, up1, ep1 = mixed[:, :, 4].T
    r2, u2, e2, rp2, up2, ep2 = mixed[:, :, 5].T
    l1 = -a * (e1 - rho * u1) + b * u1 + 0.5 * (r1 / r - u1 + 3 * e1)
    l2 = -a * (e2 - rho * u2) + b * u2 + 0.5 * (r2 / r - (r1 / r) ** 2 - u2 + 3 * e2)
    H1 = h * l1
    H2 = h * (l2 + l1 * l1)
    F1 = 0.5 * (rp1 / r - rp * r1 / r**2) + (0.5 - a * rho - b) * up1 + (a - 1.5) * ep1
    F2 = (
        0.5 * (rp2 / r - 2 * rp1 * r1 / r**2 - rp * r2 / r**2 + 2 * rp * r1**2 / r**3)
        + (0.5 - a * rho - b) * up2
        + (a - 1.5) * ep2
    )
    R2 = R * (H2 / h) + (2 * H1 * F1 + h * F2) / d
    p2 = (H2 * up + 2 * H1 * up1 + h * up2) / (z * d)
    y2 = (e2 - rho * u2) / z
    Z2 = (H2 * (ep - rho * up) + 2 * H1 * (ep1 - rho * up1) + h * (ep2 - rho * up2)) / z
    directions = np.vstack([np.eye(3), np.eye(3) + np.roll(np.eye(3), -1, axis=0), xi])
    k2 = (
        2
        * g
        * P
        * D
        * (
            (directions @ np.array([0.5, 1 / P, 1 / D])) ** 2
            - (directions[:, 1] / P) ** 2
            - (directions[:, 2] / D) ** 2
        )
    )
    lam2 = k2 / (m**3 * L0**2 * z**2)
    radius = float(
        B.linear(abs(R2[-1]), S(y2[-1], Z2[-1]), abs(lam2[-1]))
        + B.quadratic(abs(dR @ xi), S(dy @ xi, dZ @ xi), abs(lam @ xi))
    )
    kmax = (abs(p2[-1]) + radius) / lower if lower > 0 else np.inf
    # Tangency narrows the strip around the null plane of the finite row dp.
    l = np.linalg.norm(dp)
    nu = dp / l
    proj = np.eye(3) - np.outer(nu, nu)
    norm = np.linalg.norm

    def pair(a, b):
        return sqrt((6 - 8 * m) * a * a + b * b + abs(d * R) * a * b)

    def linear(dv):
        return norm(dv @ proj)

    rhs = float(B.linear(linear(dR), pair(linear(dy), linear(dZ)), linear(lam)))
    alpha = min(1, rhs / (l - A(nu))) if l > A(nu) else 1.0

    def lin(dv):
        return min(norm(dv), linear(dv) + alpha * abs(dv @ nu))

    # Reconstruct the Hessian by polarization and project its blocks.
    def quad(h):
        diag = h[:3]
        a, b, c = 0.5 * (h[3:6] - diag - np.roll(diag, -1))
        M = np.diag(diag) + np.array([[0, a, c], [a, 0, b], [c, b, 0]])
        return min(
            norm(M, 2),
            norm(proj @ M @ proj, 2)
            + 2 * alpha * norm(proj @ M @ nu)
            + alpha**2 * abs(nu @ M @ nu),
        )

    err = float(
        B.linear(quad(R2), pair(quad(y2), quad(Z2)), quad(lam2))
        + B.quadratic(lin(dR), pair(lin(dy), lin(dZ)), lin(lam))
    )
    allmax = (quad(p2) + err) / lower if lower > 0 else np.inf
    return s, bound, mu, kmax, allmax


def run(exe, data, *args):
    text = "".join(" ".join(format(x, ".17g") for x in row) + "\n" for row in data)
    out = subprocess.run(
        [str(exe), *args], input=text, text=True, capture_output=True, check=True
    )
    result = np.loadtxt(out.stdout.splitlines(), ndmin=2)
    if len(result) != len(data) * (7 if args == ("early",) else 1):
        raise ArithmeticError("Missing cut records")
    if not np.isfinite(result).all():
        raise ArithmeticError("Nonfinite integration data")
    return result


def probe(rows, exe):
    summaries = []
    for cut, flags in [(4e12, ()), (1e13, ("fine",))]:
        data = run(
            exe, np.column_stack([rows[:, 2:5], np.full(len(rows), cut)]), *flags
        )
        late = np.array(
            [sample(value, row[2], row[3], cut) for row, value in zip(rows, data)]
        )
        print(
            "late x",
            cut,
            "mu min",
            late[:, 0].min(),
            "k range",
            late[:, 1].min(),
            late[:, 1].max(),
            "upper max",
            late[:, 3].max(),
            "entry ratio max",
            late[:, 4].max(),
            flush=True,
        )
        summaries.append(late)
    diff = np.abs(summaries[0] - summaries[1])
    print("largest inter-cut change in mu and k", diff[:, 0].max(), diff[:, 1].max())
    if np.any(diff[:, :2] > 1e-7) or np.max(abs(rows[:, 4] - data[:, 0])) > 1e-8:
        raise ArithmeticError(
            "Late cuts disagree or adjusted initial D too far from seed"
        )
    mixed = []
    for row, v in zip(rows, data):
        for direction in np.vstack(
            [np.eye(3), np.eye(3) + np.roll(np.eye(3), -1, axis=0), v[2:5]]
        ):
            mixed.append(np.r_[row[2:4], v[:2], direction])
    series = (
        run(exe, mixed, "early").reshape(len(rows), 7, 7, 6, 6).transpose(0, 2, 1, 3, 4)
    )
    selected = []
    for row, v, t, l in zip(rows, data, series, late):
        corrected = np.array([l[-1], row[1], row[2], row[3], v[0]])
        observations = [canonical(corrected, f, v[2:5]) for f in t]

        def earliest(condition):
            return next(
                i for i, r in enumerate(observations) if r is not None and condition(r)
            )

        i = earliest(lambda r: True)
        j = earliest(lambda r: r[2] > 0.84)
        h, bound, mu, nominal, allcap = observations[i]
        if not 0 < bound < 1 or not 0 < nominal <= allcap < 120 or abs(l[1]) > nominal:
            raise ArithmeticError("Unexpected first-cut diagnostic")
        selected.append(
            [
                row[0],
                row[1],
                row[2],
                row[3],
                v[0],
                l[0],
                l[1],
                l[3],
                10**i,
                10**j,
                h,
                bound,
                mu,
                nominal,
                allcap,
            ]
        )
    result = np.array(selected)
    for title, col in [("first canonical entry", 8), ("first mu lower above .84", 9)]:
        print(title, dict(sorted(Counter(map(int, result[:, col])).items())))
    print(
        "first entry, max X error ratio",
        result[:, 11].max(),
        "minimum mu lower",
        result[:, 12].min(),
    )
    print(
        "first entry, max nominal cap",
        result[:, 13].max(),
        "max all-tangent cap",
        result[:, 14].max(),
    )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--resample",
        action="store_true",
        help="regenerate seeds instead of reading the saved table",
    )
    parser.add_argument(
        "--jobs", type=int, default=1, help="workers in the optional initial grid"
    )
    parser.add_argument("--save", type=Path, help="save the diagnostic table as CSV")
    args = parser.parse_args()
    src = Path(__file__).resolve()
    if args.resample:
        rows = resample(args.jobs)
    else:
        rows = np.loadtxt(
            src.with_suffix(".csv"), delimiter=",", skiprows=1, usecols=(0, 1, 2, 3, 4)
        )
    print("Exploratory cases", len(rows), flush=True)
    with TemporaryDirectory() as folder:
        exe = Path(folder) / "probe"
        subprocess.run(
            [
                "clang++",
                "-std=c++17",
                "-O3",
                "-ffp-contract=off",
                str(src.with_suffix(".cpp")),
                "-o",
                str(exe),
            ],
            check=True,
        )
        result = probe(rows, exe)
    if args.save:
        np.savetxt(
            args.save,
            result,
            fmt="%.17g",
            delimiter=",",
            header="m_seed,c_seed,g,P,D_adjusted,mu,k,late_hi,first_x,angle_x,S_norm,X_ratio,mu_lower,k_nominal_cap,k_all_cap",
            comments="",
        )


if __name__ == "__main__":
    main()
