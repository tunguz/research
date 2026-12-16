"""Order-zero radial derivative on the two Legendre coordinates. See zero_radial.md."""

from fractions import Fraction as Fr
from math import isqrt
from multiprocessing import Pool
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import zero_blocks as Z
from zero_attachment import p, scale, frac, mean
from zero_disk import line, A, P, Q, ONE, ZERO

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

D = 30
S = 10**28
R = Fr(".404")
B = Fr(5, 14)
M = Fr(3, 14)
K0 = Fr(3267, 117649)
X = Z.XS
V = Z.VS


def top(t):
    t = Fr(t)
    return -(-t.numerator * S // t.denominator)


def sqrtup(t):
    t = Fr(t)
    assert t >= 0
    return isqrt((t.numerator * S * S - 1) // t.denominator) + 1 if t else 0


def up(n):
    return -(-n // S)


def ray(t):
    k, logratio, e, w = line(t, D, with_fields=True)
    return [[frac(f[i]) for i in range(D + 1)] for f in (k, logratio)], [
        [list(map(frac, row)) for row in u] for u in (e, w)
    ]


def coeffs():
    # Newton coefficients of a polynomial with polynomial values.
    with Pool(6) as pool:
        rows = pool.map(ray, range(D + 1))

    def fl(f):
        return Q(f.numerator, f.denominator)

    def interp(data, n):
        result = [ZERO] * (n + 1)
        fac = ONE
        for i in range(n + 1):
            v = data[0] / fac(i)
            for j in range(i + 1):
                result[j] += v * fac[j]
            fac *= P([-i, 1])
            data = [data[j + 1] - data[j] for j in range(len(data) - 1)]
        assert not any(data)
        return result

    # fac is monic with consecutive integer roots, fac(i)=i!
    phi, J = [], []
    terms = []
    for n in range(D + 1):
        for f, index in [(phi, 0), (J, 1)]:
            co = interp([P([fl(v[index][n])]) for v, _ in rows], n)
            f.append([frac(poly[0]) for poly in co])
        for mode in range(2):
            a = [P([fl(y) for y in arr[mode][n]]) for _, arr in rows]
            for i, poly in enumerate(interp(a, n)):
                if not poly:
                    continue
                s = 3 if mode else 0
                weight = A**s
                base = Fr(3**i * 7 ** (n - i)) * (Fr(35, 16) if mode else 1)
                sq = frac(mean(weight * poly**2))
                parts = []
                for j in range(s, 8):
                    part = scale(j, s) * frac(mean(weight * poly * p(j, s))) ** 2
                    parts.append(sqrtup(part * base))
                    sq -= part
                parts.append(sqrtup(sq * base))
                # L2(A^j) for the three warp derivatives
                if not mode:
                    for j in range(1, 4):
                        poly = poly.derivative()
                        parts.append(sqrtup(frac(mean(A**j * poly**2)) * base))
                terms.append((mode, n, i, parts))
    return phi, J, terms


def limits(terms, s, z):
    # At radius R, bounds in units of S. s,z bound absolute direction cosines.
    x, w = ([[0] * (D + 1) for _ in range(12)] for _ in range(2))
    for mode, n, i, parts in terms:
        j = n - i
        mu = min(top(s**i * z**j), sqrtup(Fr(i, n) ** i * Fr(j, n) ** j)) if n else S
        weight = up(mu * top(R**n))
        for k, value in enumerate(parts):
            (w if mode else x)[k + 3 * mode][n] += up(weight * value)
    assert w[3][0] == S and sum(x[0][:2]) == 0
    return x, w


def system(ops):
    f, t, d, u = ops

    def form(row):
        return [(a, b, c * (S // Z.S)) for a, b, c in row]

    out = {}
    for i in X:
        out[i] = form(t[i])
        if i >= 4:
            out[i].append((0, i, Z.diagonal(i)[1] * (S // Z.S)))
    for i in V:
        out[-i] = form(f[i]) + [(0, i, Z.diagonal(i)[0] * (S // Z.S))]
    out[-3] = form(u)
    out[0] = form(d)
    return out


def close(bounds, sys, z):
    # Positive majorants for coefficients above D. Values at degrees <=D fixed.
    x, w = bounds
    xx, ww = list(map(sum, x)), list(map(sum, w))
    r = top(z * R)

    def high(i, a, b):
        shift = int(i in X)
        return sum(x[a][n] * sum(w[b][D + 1 - shift - n :]) for n in range(D + 1))

    src = {i: sum(c * high(i, a, b) for a, b, c in row) for i, row in sys.items()}
    src[0] += S * high(0, 0, 3)
    rows = {**sys, 0: sys[0] + [(0, 3, S)]}
    # h=-D(N,w)-h*(w3-1), so remove the constant from the second factor.
    dx, dw = [0] * 9, [0] * 9
    for _ in range(140):
        changed = False
        for i, row in rows.items():
            v = src[i] + sum(
                c * (xx[a] * dw[b] + dx[a] * (ww[b] + dw[b] - S * (a == 0 and b == 3)))
                for a, b, c in row
            )
            val = up(up(v))
            if i in X:
                val = up(val * r)
            t = dx if i >= 0 else dw
            if val >= t[abs(i)]:
                if val > S:
                    raise ValueError("no closure")
                t[abs(i)] = val + val // 50 + 1
                changed = True
        if not changed:
            return dx, dw
    raise ValueError("no closure")


def mul(a, b):
    # Every input vector ends with the sum of all orders >D.
    y = [0] * (D + 2)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                y[min(i + j, D + 1)] += v * w
    return [up(x) for x in y]


def times(x, a):
    return [up(v * top(x)) for v in a]


def plus(*args):
    return list(map(sum, zip(*args)))


def energy():
    from sympy import symbols, expand, Poly

    G, g, h, w, Q, H = symbols("G g h w Q H")
    P = H * g + Q * h - Q * g * g / G + 2 * G * (1 - G)
    dP = (
        P.diff(G) * g
        + P.diff(g) * h
        + P.diff(h) * G * w
        + P.diff(H) * (6 * G - 2)
        + P.diff(Q) * H
    )
    U = g / G
    v = expand(
        G
        * (
            H * (2 * U * P**2 + P * dP)
            - Q * (U**2 * P**2 + U * P * dP + dP**2)
            + (4 - 6 * G) * P**2
        )
        - P**3
    )
    polynomial = Poly(v, G, g, h, w, Q, H, domain="ZZ")
    assert polynomial.total_degree() == 8 and polynomial.degree(w) <= 2
    return [(term, abs(int(coeff))) for term, coeff in polynomial.terms()]


def series_tail(rows, dx, dw, z, ki):
    x, w = rows

    # L2 sums for E, the centered part, and the renormalized mode.
    def norms(block, tail, start, end):
        return [
            Z.root(sum(r[j] ** 2 for r in block[start:end])) for j in range(D + 1)
        ] + [sum(tail[start:end])]

    c = norms(x, dx, 0, 9)
    N = norms(x, dx, 1, 9)
    a = norms(w, dw, 3, 9)
    h = x[0] + [dx[0]]
    v = [0, top(R * z)] + [0] * D
    one = [S] + [0] * (D + 1)
    d3 = x[11] + [1]

    # Multipliers control the C^0 norm by the first two harmonics and the third derivative.
    def sup():
        return plus(h, times(3, N), times(Fr(".112"), d3))

    assert 112**2 * 720 >= 9 * 1000**2
    for _ in range(80):
        val = times(27, mul(mul(v, a), plus(one, times(B, sup()))))[-1]
        if val <= d3[-1]:
            break
        d3[-1] = val + val // 50 + 1
        assert d3[-1] < S
    else:
        raise ArithmeticError("third derivative tail")
    d1 = x[9] + [3 * N[-1] + up(top(Fr(".13")) * d3[-1])]
    d2 = x[10] + [5 * N[-1] + up(top(Fr(".41")) * d3[-1])]
    assert 13**2 * 60 > 10000 and 41**2 * 6 > 10000

    # sup on [-1/2,1/2] by the fundamental theorem and weighted L2.
    def center(i, lo, hi):
        a = Fr(sqrtup(2 * Fr(4, 3) ** i), S)
        b = Fr(sqrtup(2 * Fr(4, 3) ** (i + 1)), S)
        return plus(times(a, lo), times(b, hi))

    fields = [
        times(M, plus(one, times(B, sup()))),
        times(M * B, center(1, d1, d2)),
        times(M * B, center(2, d2, d3)),
        times(27 * B * Fr(sqrtup(2 * Fr(4, 3) ** 3), S), mul(v, a)),
        times(B, plus(one, times(Fr(9, 14), plus(h, N)))),
        times(B, plus(one, times(4 * Fr(9, 14), c))),
    ]
    # G, G', G'', W, Q, Q'. Only W uses L2, and occurs at most twice.
    # Average the conserved polynomial over the central interval.
    total = 0
    for exponents, coeff in ki:
        prod = one
        for exp, field in zip(exponents, fields):
            for _ in range(exp):
                prod = mul(prod, field)
        total += coeff * prod[-1]
    return Fr(total, S) / K0 / B**2


def angular(phi):
    # Bound Phi=(K/K0-1)/b^2, with radial derivative divided by radius.
    assert not any(phi[0]) and all(not any(row) for row in phi[1::2])
    zz, sz, ss = 7 * phi[2][0], phi[2][1], 3 * phi[2][2]
    cap = Fr("-3.2")
    assert ss < cap and zz < cap and (cap - ss) * (cap - zz) > 21 * sz**2 / 4
    total = 0
    for n in range(4, D + 1, 2):
        for i, v in enumerate(phi[n]):
            j = n - i
            f = Fr(3**i * 7**j) * Fr(i, n) ** i * Fr(j, n) ** j
            total += abs(v) * Fr(sqrtup(f), S) * n * Fr(2, 5) ** (n - 2)
    return total


def geometry(phi, J):
    from zero_schur import monomial

    assert not any(any(row) for row in J[::2])
    assert J[1] == [0, -Fr(3, 7)] and Fr(3, 7) ** 2 * 3 > Fr(".74") ** 2
    zz, sz, ss = 7 * phi[2][0], phi[2][1], 3 * phi[2][2]
    assert ss > -18 and zz > -18 and (18 + ss) * (18 + zz) > 21 * sz**2 / 4
    r = Fr(".164")
    e = Fr(".01")
    for f, major in [(phi, Fr(".000017")), (J, Fr(2))]:
        norm, loss, hess = Fr(0), Fr(0), Fr(0)
        for n, row in enumerate(f):
            co = [
                abs(v) * Fr(sqrtup(3**i * 7 ** (n - i)), S) for i, v in enumerate(row)
            ]
            value = sum(v * monomial(i, n - i) for i, v in enumerate(co))
            norm += value * Fr(".4") ** n
            if n < 3:
                continue
            loss += value * r ** (n - 2)
            ss = sum(a * i * (i - 1) * monomial(i - 2, n - i) for i, a in enumerate(co))
            sz = sum(
                a * i * (n - i) * monomial(i - 1, n - i - 1) for i, a in enumerate(co)
            )
            zz = sum(
                a * (n - i) * (n - i - 1) * monomial(i, n - i - 2)
                for i, a in enumerate(co)
            )
            hess += (max(ss, zz) + sz) * r ** (n - 2)
        loss += major * (r / Fr(".4")) ** (D + 1) / r**2
        hess += 2 * major * ((r + e) / Fr(".4")) ** (D + 1) / e**2
        if f is phi:
            assert loss < Fr(".154")
            assert (Fr("3.2") - loss) * r**2 * B**2 > Fr(".01")
            assert hess < Fr("2.6")
        else:
            assert norm < 1
            assert hess < Fr(".29")
    assert Fr(".74") - r * Fr(".29") > Fr(".69")
    assert Fr("3.8") / (Fr("38.6") * r) > Fr(".29") / Fr(".69")
    print("PASS at .164: K/K0 < .99 on the boundary, Hessian variations < 2.6, .29")
    print("PASS strict convexity, normal rotation and slope extrema inside .164")


def main():
    phi, J, terms = coeffs()
    finite = angular(phi)
    assert finite < Fr("3.904")
    print("PASS quadratic radial margin 6.4, degrees 4 through", D, "cost < 3.904")
    print("cell  upper bound on weighted Phi tail in units of 10^-9")
    sys = system(Z.operators())
    ki = energy()
    for i in range(24):
        s = Fr(i + 1, 24)
        z = Fr(sqrtup(1 - Fr(i, 24) ** 2), S)
        rows = limits(terms, s, z)
        dx, dw = close(rows, sys, z)
        loss = series_tail(rows, dx, dw, z, ki)
        slope = loss / R**2 / (1 - Fr(".4") / R)
        assert loss < Fr(".000017") and slope < Fr(".011")
        assert Fr("6.4") - finite - slope > Fr("2.485")
        print(i, -(-loss * 10**9 // 1))
    print("PASS 24 cells: weighted tail < .000017, radial cost < .011")
    print("PASS dPhi/dr < -2.485 r for 0 < r <= .4")
    geometry(phi, J)


if __name__ == "__main__":
    main()
