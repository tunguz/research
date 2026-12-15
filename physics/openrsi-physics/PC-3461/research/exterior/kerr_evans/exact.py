"""Reproduce the rational inputs and prove endpoint identities at symbolic frequency."""

import sympy as S
from coeffs import data
from junction import drop, terms
import reduce


def endpoints():
    a = reduce.alpha2
    r = reduce.beta_ratio
    assert a == S.Rational(2793, 16900)
    assert r == S.Rational(685, 2184)
    k = S.Symbol("k", positive=True)
    lam = k / S.sqrt(a)

    def at(i):
        return [
            sum(S.Rational(c, d) * lam**m for n, m, c, d in line if n == i)
            for line in data[:201]
        ]

    def num(i):
        return S.Matrix(10, 20, at(i)[1:])

    assert all(c > 0 and d > 0 and n >= 2 and m == 0 for n, m, c, d in data[0])
    assert max(n for line in data[:201] for n, m, c, d in line) == 17
    assert num(0)[:, 10:].is_zero_matrix and num(1)[:, 10:].is_zero_matrix
    assert all(n == 0 for line in data[201:] for n, m, c, d in line)
    I = S.eye(20)
    d0 = at(2)[0]
    E = S.eye(10)
    # y^2 d_y U = (M0 + y M1 + ...) U, with U=(Q,y/(y+k) DQ)/ingoing
    R0 = num(0)[:, :10] / d0
    R1 = (num(1)[:, :10] - R0 * at(3)[0]) / d0
    B0 = num(2)[:, 10:] / d0
    L = S.zeros(20)
    L[:10, 10:] = E
    L[10:, :10] = R0 / k**2
    M1 = -r * k * I
    M1[:10, 10:] = E
    M1[10:, :10] = R1 / k - R0 / k**2
    M1[10:, 10:] += B0 + E
    Z = L**4
    P = Z * (I + L) / 2
    W = ((I - Z) * (I + L + L**2 + L**3) + (Z - P) / 2) / k
    assert L**6 == Z and P**2 == P
    assert P.trace() == 5
    ix = [4, 5, 6, 8, 9]
    assert P.extract(ix, ix).det() == S.Rational(1, 48)
    assert (P * M1 * P).applyfunc(S.expand).is_zero_matrix
    assert (
        P[:4, :].is_zero_matrix
        and (W * M1 * P)[0, :].applyfunc(S.expand).is_zero_matrix
    )
    assert num(17) == at(17)[0] * S.zeros(10, 10).row_join(-2 * E)
    print(
        "Both endpoint matrices, horizon regularity and rank-five projection verified."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    endpoints()
    assert reduce.junction() == (drop, terms)
    print("Gauge and constraint minors verified.")
    assert reduce.coefficients() == data
    print("All angular identities and radial coefficients verified.")
