"""Cross-check the order-one matrix construction against the original energy.

Uses FLINT rational polynomials to evaluate the unsimplified formula.
The independent interval sign check is in one_comparison.py.
"""

from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpq as Q, fmpq_poly as P
from one_comparison import CUTS, ROOT, algebra

if not __debug__:
    raise RuntimeError("Enable assertions.")

x = P([0, 1])
d = 1 - x * x
b = Q(5, 26)
m = Q(7, 26)
C = 16 * d**3 * (3 * x**2 + 1)
Z = 16 * x * d**3
N = m * (16 * d**3 * (4 * x) ** 2 + 3 * C)
cheb = [P([1]), x]
for _ in range(8):
    cheb.append(2 * x * cheb[-1] - cheb[-2])


def rat(y):
    return Q(int(y.p), int(y.q))


def convert(ns, key):
    poly = ns["sy"].Poly(ns[key], ns["x"])
    return P([rat(a) for a in reversed(poly.all_coeffs())])


def parse(row):
    it = iter(Q(int(e), 10**8) for e in row.split())

    def read(parity):
        return sum((next(it) * p for p in cheb[parity::2]), P([]))

    scale = Q(-3, 50)

    def channel(alpha, beta, r, c):
        beta = beta - beta(1) - alpha(1) / 3
        return alpha, beta, r, c

    top = channel(read(1), read(0), scale * read(0), scale**2 * read(1))
    mixed = channel(P([]), P([]), read(1), scale * read(0))
    eta = next(it)
    r = read(0)
    const = channel(read(1), read(0), r, read(1))
    assert eta > 0 and next(it, None) is None
    return (top, mixed, const), [Q(1), eta]


def test(ns, row, band, side, chi):
    params, weights = parse(row)
    h = b * CUTS[5 * (chi // 3) + band + side] / 100
    z = h - b
    data = [ns["R"](int(v), 10**8) for v in row.split()]
    generated, eta, tails, actual_h, actual_z = ns["data"](data, band, side)
    assert h == rat(actual_h) and z == rat(actual_z)
    assert weights == list(map(rat, eta))
    A, B = convert(ns, "A"), convert(ns, "B")
    L, J = 2 * (1 - m), 2 * (1 - 2 * m)
    # Compute the linear terms after splitting the three exponentials.
    cu0 = (
        h * (d * A.derivative()).derivative()
        - (2 * m - L) * A
        - (2 * m + L - J) * B
        + N
        - chi
    )
    cv0 = h * (d * B.derivative()).derivative() - L * A + (L + 2 * J) * B
    assert cu0 == convert(ns, "U0") + z * convert(ns, "T1")
    assert cv0 == convert(ns, "V0") + z * convert(ns, "T2")
    assert convert(ns, "g") == N - chi - 2 * m * (A + B)
    assert convert(ns, "l") == -L * (A - B) and convert(ns, "jj") == -J * B
    basis = [4 * x, P([1])]
    for k, (i, j) in enumerate(((0, 0), (1, 0), (1, 1))):
        t = basis[i] * basis[j]
        alpha, beta, r, c = params[k]
        tail = b * h * alpha(1)
        assert tail == (rat(tails[i]) if i == j else 0)
        # The first derivative from the unintegrated energy to its Jacobi form.
        T = h * (2 * d**3 * d.derivative() * t + d**4 * t.derivative() / 2)
        if k == 0:
            T -= z * d * Z
        else:
            primitive = (d**3 * t).integral()
            avg = (primitive(1) - primitive(-1)) / 2
            delta = b * 12 - h * (8 if k == 1 else 4)
            T += delta * (avg * (x + 1) - primitive + primitive(-1))

        def D(p, w):
            return (d**2 * p).derivative() + d * w * p

        def raw(e, w):
            energy = (
                (16 * m * (1 + e) - 2) * d**3 * t
                - 2 * h * d**2 * (d.derivative() + 2 * w) ** 2 * t
                - h * D(basis[i], w) * D(basis[j], w)
            )
            if i == j:
                energy += weights[i] * (
                    (cu0 + h * w * A.derivative() - N) * e
                    + chi * b * Q(196, 10000)
                    - Q(15, 10000)
                )
            storage = T + b * h * (alpha * w**2 + beta * w**3) + h * d * r * w + d * c
            partial = b * h * (2 * alpha * w + 3 * beta * w * w) + h * d * r
            if k == 0:
                storage += h * C * w
                partial += h * C
            if not w:
                assert storage(1) == storage(-1) == 0
            # d times the full weighted total derivative, using the phase ODE.
            return (
                d * energy
                + d * storage.derivative()
                + w * storage
                + partial * (d * (3 * m * e + z) / h + x * w - w * w)
            )

        terms = generated[k].terms()
        assert all(iw <= 4 and ie <= 1 and iz == 0 for (_, iw, ie, iz), _ in terms)
        for w in range(-2, 3):
            for e in (0, 1):
                actual = sum(
                    (rat(co) * x**ix * w**iw * e**ie for (ix, iw, ie, _), co in terms),
                    P([]),
                )
                actual = d * actual + tail * w**2 * (2 - 2 * x * w + Q(2, 3) * w**2)
                assert actual == raw(e, w), (band, side, k, e, w)
        # Both sides have degree at most four in w and one in e.


def main():
    rows = (ROOT / "one_comparison_coefficients.txt").read_text().strip().split("\n\n")
    assert len(rows) == 10 and CUTS[0] == 55 and CUTS[-1] == 104
    for start, chi in ((0, 0), (5, 3)):
        with TemporaryDirectory() as folder:
            ns = algebra(Path(folder), chi, CUTS[start : start + 6])
            for band in range(5):
                for side in (0, 1):
                    test(ns, rows[start + band], band, side, chi)
        print("PASS reconstructed all 30 trial entries for chi =", chi)


if __name__ == "__main__":
    main()
