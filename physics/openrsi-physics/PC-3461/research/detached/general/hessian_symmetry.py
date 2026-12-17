"""Arb check of stationary points of the Kerr comparison on the symmetric sheet.

See hessian_symmetry.md. Use python-flint 0.6.0. Run with --generate for
an optional, untrusted search for centers.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verify_odd_peaks import (
    B,
    Jet,
    col,
    eye,
    grads,
    mesh,
    reduced,
    seed,
    series,
    settings,
    split,
    var,
)

gamma = B(2).sqrt()


def log(z):
    return Jet(z.v.log(), z.d / z.v, z.h / z.v - z.d * z.d.transpose() / (z.v * z.v))


def objective(x, K):
    g, u, a, e = var(x)
    m = (2 - a) / 6
    return (log(K) - (3 * log(m) + 2 * log(1 - m) + log(1 - 2 * m)) * gamma) * 2 / 3


def generate(n):
    N, _ = settings(n)
    x = seed(n)
    for degree in [48] * 4 + [N] * 2:
        E, _, K = series(x, degree, mesh(n))
        f, D, *_ = reduced(E, objective(x, K))
        x = (col(x) - D.solve(f)).mid().entries()
    print(n, *[z.str(90, radius=False) for z in x], flush=True)


def verify(n):
    data = Path(__file__).with_suffix(".txt").read_text().splitlines()
    (row,) = [r.split()[1:] for r in data if r.strip() and int(r.split()[0]) == n]
    x = [B(z).mid() for z in row]
    N, r = settings(n)
    E, _, K = series(x, N, mesh(n), True)
    f, D, *_ = reduced(E, objective(x, K))
    C = D.mid().inv()
    assert abs(C.det()) > 0
    radius = B(2) ** (-r)
    eta = max(z.abs_upper() for z in (C * f).entries()) / radius
    X = [z + B(0, radius) for z in x]
    g, u, a, e = X
    assert 0 < g < 1 and 0 < a < 2 and e > 0 and a * u + 2 * g * (1 - g) > 0
    E, T, K = series(X, N, mesh(n), True, n)
    assert K.v > 0
    _, D, mu, H, d = reduced(E, objective(X, K))
    J = eye(4) - C * D
    L = max(sum(J[i, j].abs_upper() for j in range(4)).abs_upper() for i in range(4))
    assert eta + L < 1, (n, eta, L)
    v = split(grads(T))[2]
    m = (2 - a) / 6
    log_second = -3 / m**2 - 2 / (1 - m) ** 2 - 4 / (1 - 2 * m) ** 2
    corr = (
        gamma * 2 / 3 * (log_second / 36 + (m**-2 + (1 - m) ** -2) / 2) * v[2, 0] ** 2
    )
    first = (d.transpose() * H * d)[0, 0]
    second = (
        (v.transpose() * H * v)[0, 0]
        - 2 * mu[2, 0] * (v.transpose() * E[2].d)[0, 0] / e
        + corr
    )
    dell = -d[2, 0] / a**2
    dh = -v[2, 0] / (2 * a)
    assert abs(dell) > 0 and abs(dh) > 0
    length = first / dell**2
    tilt = second / dh**2
    print(
        n,
        "K",
        K.v.str(20),
        "length",
        length.str(10),
        "tilt",
        tilt.str(10),
        "contraction",
        (eta + L).str(6),
        flush=True,
    )
    assert length < 0 and tilt > 0


if __name__ == "__main__":
    args = sys.argv[1:]
    action = verify
    if args and args[0] == "--generate":
        action = generate
        args = args[1:]
    for n in map(int, args) if args else range(1, 12, 2):
        action(n)
