"""Cubic spinor turns, exact elimination through 12. Requires only SymPy.

Blocks are a I for straight steps, d I on reversals and
b I + c i sigma . (u cross v) on turns, with the standard Pauli matrices.
At a match lambda != 0, so the quadratic coefficient -6 lambda d^2 forces
d=0. We test the remaining parameters over C. Input z_n = n f_n / 12
comes from the even cubic pressure coefficients f_4,...,f_12 in
Arisue and Fujiwara (2003), Table I, checked by the open-box calculation.
"""

from collections import defaultdict

import sympy as sp


a, b, c = sp.symbols("a b c")
TARGET = {4: 1, 6: 11, 8: 125, 10: 1650, 12: 24044}


def multiply(r, d):
    """Signed product q_r q_d in the basis q_0 = I and q_j = i sigma_j."""
    if r == 0:
        return 1, d
    if d == 0:
        return 1, r
    if r == d:
        return -1, 0
    # q_1 q_2 = -q_3 and cyclic permutations.
    return (-1 if (d - r) % 3 == 1 else 1), 6 - r - d


def transitions(u, v, r):
    """Expand q_r T_uv as (increase in b and c powers, basis, sign)."""
    if v == -u:
        return
    if v == u:
        yield 0, 0, r, 1
        return
    yield 1, 0, r, 1
    i, j = abs(u), abs(v)
    cross = (1 if u * v > 0 else -1) * (1 if (j - i) % 3 == 1 else -1)
    sign, index = multiply(r, 6 - i - j)
    yield 0, 1, index, cross * sign


def series(stop=12):
    """Half the closed-walk trace with first ray +x, including the closing turn.

    At length n a term b^i c^j also has n-1-i-j straight factors before
    closure. The state tracks displacement, last ray, basis, and i,j.
    """
    front = {(1, 0, 0, 1, 0, 0, 0): 1}
    answer = {}
    for n in range(2, stop + 1):
        new = defaultdict(int)
        for (x, y, z, u, r, i, j), count in front.items():
            for v in (1, -1, 2, -2, 3, -3):
                p = x + (v == 1) - (v == -1)
                q = y + (v == 2) - (v == -2)
                w = z + (v == 3) - (v == -3)
                if abs(p) + abs(q) + abs(w) > stop - n:
                    continue
                for di, dj, s, sign in transitions(u, v, r):
                    new[p, q, w, v, s, i + di, j + dj] += count * sign
        front = {k: v for k, v in new.items() if v}
        if n % 2:
            continue
        coeff = defaultdict(int)
        for (x, y, z, u, r, i, j), count in front.items():
            if x or y or z:
                continue
            for di, dj, s, sign in transitions(u, 1, r):
                if s == 0:
                    coeff[i + di, j + dj] += count * sign
        answer[n] = sp.Add(*(v * a**(n - i - j) * b**i * c**j
                             for (i, j), v in coeff.items() if v))
    return answer


def eliminate(h):
    """Return G_8,G_10,G_12 for the chart fixing one nonzero turn weight.

    For physical parameters equal to scale times the chart variables,
    scale^2 = 11 h_4 / h_6, lambda = -h_6^2 / (121 h_4^3).
    """
    g = {}
    for n in (8, 10, 12):
        k = n // 2 - 2
        g[n] = sp.expand(11**k * h[4]**(k - 1) * h[n] - TARGET[n] * h[6]**k)
    return g


def resultant(f, g):
    return sp.Poly(sp.resultant(f, g, a), c, domain=sp.QQ)


def verify():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    H = series()
    assert H[2] == 0 and H[4] == 4 * b**4 - 24 * b**2 * c**2 + 4 * c**4
    # The chart b=0, c=1 already fails through 10. If b=c=0 then H_4=0.
    h0 = {n: p.subs({b: 0, c: 1}) for n, p in H.items()}
    axis = eliminate(h0)
    assert sp.gcd(axis[8], axis[10]) == 16
    assert sp.gcd(axis[8], 121 * h0[4]**3 + 4 * h0[6]**2) == 16
    # The chart b=1 has coordinate c = original c/b.
    h = {n: p.subs(b, 1) for n, p in H.items()}
    K = c**4 - 6 * c**2 + 1
    assert h[4] == 4 * K
    g = eliminate(h)
    r10 = resultant(g[8], g[10])
    r12 = resultant(g[8], g[12])
    k = sp.Poly(K, c, domain=sp.QQ)
    assert (r10.degree(), r12.degree()) == (120, 160)
    assert r10.gcd(r12) == k**12
    # With the multiplier fixed at 1/4, orders through 10 suffice.
    fixed = sp.expand(121 * h[4]**3 + 4 * h[6]**2)
    rf = resultant(g[8], fixed)
    assert rf.degree() == 80 and rf.gcd(r10) == k**8

    # Sharpness. Each residual root produces an affine common root in a,
    # since leading coefficients do not vanish there. h6 cannot vanish,
    # so we can recover a nonzero scale and the multiplier in both cases.
    for p, degree, leading in ((g[8], 4, -6384), (g[10], 6, -1999360),
                               (fixed, 4, 576)):
        poly = sp.Poly(p, a)
        assert poly.degree() == degree
        assert sp.expand(poly.LC() - leading * K**(degree // 2)) == 0
    bad = k * resultant(h[6], h[8])
    for r, m, count in ((r10, 12, 72), (rf, 8, 48)):
        p = r.exquo(k**m)
        assert p.degree() == count and p.is_sqf and p.gcd(bad).is_one

    # Standard spin transport with the plus sign in b I + c i sigma.(u x v).
    point = {a: 1, b: 1 / sp.sqrt(2), c: 1 / sp.sqrt(2)}
    assert [sp.expand(H[n].subs(point)) for n in (4, 6, 8)] == [
        -4, -44, -180 - 128 * sp.sqrt(2)]
    print("Arbitrary complex multiplier: 72 surviving turn ratios through 10, none through 12")
    print("Multiplier 1/4: 48 surviving turn ratios through 8, none through 10")
    print("Standard plus-sign transport at 1/4 first fails at 8")


if __name__ == "__main__":
    verify()
