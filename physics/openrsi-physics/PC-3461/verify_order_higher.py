"""Build the exact algebraic part of ORDER_HIGHER.md and run the interval proof.

Required: Python 3, SymPy and a C++17 compiler with IEEE binary64.
All generated files are confined to a fresh temporary directory.
"""

from fractions import Fraction
from math import factorial, nextafter, inf
from pathlib import Path
import subprocess
import sys
import shutil
import tempfile

import sympy as sy

x, w, e, z = sy.symbols("x w e z")
R = sy.Rational
d = 1 - x * x
# Each record lists the number of Chebyshev coefficients per polynomial,
# the cut points in percent of b, and bounds for e (in hundredths) and |w|.
settings = {
    4: (5, [45, 65, 106], 221, 10),
}
n = int(sys.argv[1]) if len(sys.argv) == 2 else 4
mo, cut, top, width = settings[n]
bands = [R(h, 100) for h in cut]
ceiling = R(top, 100)
degree = max(2 * n + 7, 2 * mo + 3)
b = R(10, 3 * (n + 3) * (n + 4) - 8)
m = (1 - b) / 3
L, J = 2 * (1 - m), 2 * (1 - 2 * m)
K = m**3 * L**2 * J
ordr = [n] + list(range(n))
P = [sy.jacobi(i, 3, 3, x) for i in ordr]
lam = [i * (i + 7) for i in ordr]
indices = [(i, j) for i in range(n + 1) for j in range(i + 1)]
D = lambda f: sy.diff(f, x)


def solve_c():
    p = 10 * D(d) * P[0] ** 2 + d * D(P[0] ** 2) / 2
    sol = 0
    for i in range(2 * n, -1, -2):
        sol += -sy.expand(p - d * D(sol) + 5 * x * sol).coeff(x, i + 1) * x**i / (i + 5)
    return sy.factor(sol * d**3)


C = solve_c()
N = sy.expand(m * (16 * d**3 * P[0] ** 2 + 3 * C))


def solve_ab():
    A = B = sy.Integer(0)
    for i in range(2 * n + 6, -1, -2):
        T = sy.Matrix(
            [
                [2 * m - L + b * i * (i + 1), 2 * m + L - J],
                [L, -L - 2 * J + b * i * (i + 1)],
            ]
        )
        vec = sy.Matrix(
            [
                N.coeff(x, i) + b * (i + 1) * (i + 2) * A.coeff(x, i + 2),
                b * (i + 1) * (i + 2) * B.coeff(x, i + 2),
            ]
        )
        a, c = T.inv() * vec
        A += a * x**i
        B += c * x**i
    return A, B


A, B = solve_ab()
T1, T2 = D(d * D(A)), D(d * D(B))
g, l, jj = N - 2 * m * (A + B), -L * (A - B), -J * B
Z0 = sy.factor(sy.integrate(sy.expand(C - (lam[0] + 4) * d**3 * P[0] ** 2), x) / d)


def check(f):
    if sy.cancel(f) != 0:
        raise AssertionError(sy.factor(f))


check(D(C) + x * C / d - 10 * d**2 * D(d) * P[0] ** 2 - d**3 * D(P[0] ** 2) / 2)
check(b * T1 - (2 * m - L) * A - (2 * m + L - J) * B + N)
check(b * T2 - L * A + (L + 2 * J) * B)
check(D(d * Z0) - C + (lam[0] + 4) * d**3 * P[0] ** 2)
for a, p in zip(lam, P):
    check(D(d**4 * D(p)) + a * d**3 * p)


def jacobi_identities():
    # Uniform in the degree. Work modulo d p'' = 8 x p' - mu p.
    mu, p, v = sy.symbols("mu p v")

    def diff(f):
        return D(f) + sy.diff(f, p) * v + sy.diff(f, v) * (8 * x * v - mu * p) / d

    S = d**3 * p**2
    C = d**3 * ((mu * d + 4) * p**2 - 7 * x * d * p * v + d**2 * v**2)
    Z = d**3 * (mu * x * p**2 + (1 - 7 * x**2) * p * v + x * d * v**2) / 2
    H = C - S / 2
    T = d**2 * ((d * v - 7 * x * p / 2) ** 2 + (mu * d + 21 - 49 * x**2 / 4) * p**2)
    check(diff(C) + x * C / d - 10 * d**2 * D(d) * p**2 - d**3 * p * v)
    check(diff(d * Z) - C + (mu + 4) * S)
    check(diff(d * H) + x * (16 * S + 3 * C))
    check(diff(H) + x * T)
    check(d * T - H - R(35, 2) * S)


def unpack(raw, last):
    coeff = iter(raw)
    eta = [sy.Integer(1)]
    out = []

    def poly(parity):
        return sum(next(coeff) * sy.chebyshevt(2 * i + parity, x) for i in range(mo))

    for i, j in indices:
        od = (ordr[i] + ordr[j]) % 2
        if i == j == 0:
            alpha, beta = poly(1), poly(0)
            a, c = poly(0), poly(1)
            r = z if last else R(-3, 50)
            a *= r
            c *= r**2
        else:
            if i == j:
                eta.append(next(coeff))
            a = poly(od)
            if i == j:
                alpha, beta = poly(1), poly(0)
            else:
                alpha = beta = sy.Integer(0)
            c = poly(1 - od)
            if j == 0:
                c *= z if last else R(-3, 50)
        beta = beta - beta.subs(x, 1) - alpha.subs(x, 1) / 3
        out.append((alpha, beta, a, c))
    assert next(coeff, None) is None
    assert all(c > 0 for c in eta)
    return eta, out


def channel(i, j, data, weight, H, S):
    # Remove the common positive endpoint square before expanding.
    # H is the actual phase parameter. S is H-b, or its formal variable z.
    # The interval calculation adds the terms containing Gamma, W and
    # the square from the upper bound on v.
    p = P[i] * P[j]
    alpha, beta, a, c = data
    k = R(lam[i] + lam[j], 2)
    if i == j == 0:
        V = -w * S * Z0
    else:
        v = sy.integrate(sy.expand(d**3 * p), x)
        avg = (v.subs(x, 1) - v.subs(x, -1)) / 2
        if i != j:
            check(avg)
        q = sy.cancel((avg * (x + 1) - v + v.subs(x, -1)) / d)
        factor = b * (lam[0] - k) - S * (k + 4)
        V = (
            16 * m * d**3 * p * e
            + factor * (avg + q * w)
            - H * w * (10 * d**2 * D(d) * p + d**3 * D(p) / 2)
        )
        if i == j:
            V -= weight * N * e
    V -= 9 * H * d**2 * p * w**2
    ep = 3 * m * e + S
    tail = alpha.subs(x, 1)
    assert (i != j and tail == 0) or (i == j and tail > 0), (i, j, tail)
    add = sy.cancel(
        (
            d * D(alpha)
            + 2 * x * alpha
            - 2 * tail
            + (d * D(beta) + 3 * x * beta - alpha + 2 * x * tail) * w
            - 2 * (beta + tail / 3) * w * w
        )
        / d
    )
    V += b * H * w * w * add + b * (2 * alpha * w + 3 * beta * w * w) * ep
    V += H * (D(a) * d - x * a) * w + a * d * ep + D(c) * d - 2 * x * c + c * w
    if i == j:
        V += weight * e * (T1 * S + H * w * D(A))
    return sy.Poly(V, x, w, e, z), b * H * tail


def data(raw, band, row):
    near = band == len(bands) - 2
    H, S = (b + z, z) if near else (b * bands[band + row], b * (bands[band + row] - 1))
    eta, channels = unpack(raw, near)
    signal = []
    tails = []
    for (i, j), args in zip(indices, channels):
        mat, tail = channel(i, j, args, eta[i], H, S)
        signal.append(mat)
        if i == j:
            tails.append(tail)
    return signal, eta, tails, H, S


def pair(a):
    # Emit exact binary64 bounds in C++ hexadecimal notation.
    if a == 0:
        return "I(0)"
    q = Fraction(a)
    t = float(q)
    if t == q:
        return "I(" + t.hex() + ")"
    aa, bb = (t, nextafter(t, inf)) if t < q else (nextafter(t, -inf), t)
    assert aa < q < bb
    return "I(" + aa.hex() + "," + bb.hex() + ")"


def write_poly(f, name):
    t = sy.Poly(f, x)
    assert t.degree() <= degree
    return (
        "    " + name + " = {" + ",".join(map(pair, reversed(t.all_coeffs()))) + "};\n"
    )


def generate(file, raws):
    with Path(file).open("w") as out:
        out.write("void setup(){\n")
        for f, name in [
            (g, "g"),
            (l, "l"),
            (jj, "j"),
            (D(A), "Ap"),
            (D(B), "Bp"),
            (T1, "Ta"),
            (T2, "Tb"),
        ]:
            out.write(write_poly(f, "source." + name))
        for idx, vec in enumerate(raws):
            for row in range(2 if idx < len(bands) - 2 else 1):
                mats, eta, tails, H, S = data(vec, idx, row)
                out.write("  { auto &a = seeds[" + str(2 * idx + row) + "];\n")
                out.write(
                    "    a.H = "
                    + pair(H.subs(z, 0))
                    + "; a.S = "
                    + pair(S.subs(z, 0))
                    + ";\n"
                )
                out.write("    a.eta = {" + ",".join(map(pair, eta)) + "};\n")
                out.write(
                    "    a.tail = {"
                    + ",".join(pair(t.subs(z, 0)) for t in tails)
                    + "};\n"
                )
                assert eta[0] == 1
                for i, mat in enumerate(mats):
                    entries = {}
                    for (X, W, E, Z), v in mat.terms():
                        assert X <= degree and E <= 1 and W <= 4 - 2 * E and Z <= 2
                        if idx == len(bands) - 2:
                            assert E + W + Z >= (
                                2 if i == 0 else 1 if indices[i][1] == 0 else 0
                            )
                        terms = entries.setdefault((E, W, Z), {})
                        terms[X] = v
                    for (E, W, Z), vs in entries.items():
                        out.write("    a.coef[%d][%d][%d][%d] = {" % (E, W, Z, i))
                        out.write(
                            ",".join(pair(vs.get(k, 0)) for k in range(max(vs) + 1))
                            + "};\n"
                        )
                out.write("  }\n")
        out.write("}\n")


def identities():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    c = 51 * b / 10
    rho = R(6, 5) * b
    Kstar = R(32, 729)
    R0 = m**3 * L * sum(c**i / factorial(i) for i in range(7))
    assert K > Kstar * (1 - rho**2) ** 3
    assert R0 > R(4, 81) * (1 + rho) ** 2
    f = sy.Poly(sy.cancel(x**3 * (6 * x - 4 + R0 / x**3 + K * x**3 / R0**2)), x)
    assert f.eval(0) > 0 and f.count_roots(0, 1) == 0
    pimin, pimax = R(157, 50), R(22, 7)
    length = R(7, 10) * (n + 1) * pimax + R(45, 16) + R(61, 20) + R(8, 5)
    assert (pimin / length) ** 2 > b * bands[0] and bands[-1] >= R(53, 50)
    assert 0 < bands[0] < bands[-2] < 1 and all(a < c for a, c in zip(bands, bands[1:]))
    assert 16 * m - 2 == b * (lam[0] + 4) and n % 2 == 0 and n >= 4
    sy.Poly(sy.cancel(Z0 / d), x)
    C0 = 1 + 2 / (b * bands[0])
    assert C0 / (1 - 1 / (4 * C0)) < width**2 and ceiling > 1 / m - 1
    c = R(35, 100)
    assert 2 * c**43 / (43 * (1 - c**2)) < R(1, 2**63)
    assert R(1, 512) ** 6 / (8 * (1 - R(1, 512))) < R(1, 2**55)
    # Conjugation and integration by parts in the spectral form.
    G, H = sy.symbols("G H")
    for i, j in indices:
        p = P[i] * P[j]
        kap = R(lam[i] + lam[j], 2)

        def derivative(f):
            return D(d**2 * f) + d * w * f

        raw = (
            (16 * G - 2) * d**3 * p
            - 2 * H * d**2 * (D(d) + 2 * w) ** 2 * p
            - H * derivative(P[i]) * derivative(P[j])
        )
        flux = 2 * d**3 * D(d) * p + d**4 * D(p) / 2
        integrated = (
            ((16 * G - 2) - H * (4 + kap)) * d**3 * p
            - H * w * (10 * d**2 * D(d) * p + d**3 * D(p) / 2)
            - 9 * H * d**2 * p * w**2
        )
        check(raw - integrated + H * (D(flux) + w * flux / d))
    # Pointwise logarithmic multipliers and the quadratic lower bound.
    u, v, Du, Dl, Dj = sy.symbols("u v Du Dl Dj")
    G0, L0, J0 = m * (1 + u + Du), L * (1 + v - u + Dl), J * (1 - u - 2 * v + Dj)
    check(
        -A * (2 * G0 - 2 + L0)
        - B * (2 * G0 - L0 + J0)
        + b * (T1 * u + T2 * v)
        - g * Du
        - l * Dl
        - jj * Dj
        + N * (u + Du)
    )
    a, l0, j0, Cu, Cv, inv = sy.symbols("a l0 j0 Cu Cv inv")
    h = l0 - 2 * j0
    form = (
        a * (e - u)
        + (l0 + j0) * (u - e / (1 + e))
        + Cu * u
        + (Cv - h * e / (1 + e)) * v
        + v**2 / (4 * inv * (1 + e))
    )
    v0 = 2 * inv * (h * e - Cv * (1 + e))
    reduced = (
        -inv * Cv**2
        + (Cu + inv * (2 * h * Cv - Cv**2)) * e
        + (a - Cu - l0 - j0) * (e - u)
        + (l0 + j0 - inv * h**2) * e**2 / (1 + e)
    )
    check(form - reduced - (v - v0) ** 2 / (4 * inv * (1 + e)))
    # Total derivative used by every entry of the matrix.
    alpha, beta, r, t = [sy.Function(name)(x) for name in ("alpha", "beta", "r", "t")]
    ep = 3 * m * e + H - b
    storage = b * H * (alpha * w**2 + beta * w**3) + H * d * r * w + d * t
    dot = (
        D(storage)
        + storage * w / d
        + sy.diff(storage, w) * (ep / H + (x * w - w**2) / d)
    )
    check(
        dot
        - b
        * H
        * w**2
        * (
            D(alpha) * d
            + 2 * x * alpha
            + (D(beta) * d + 3 * x * beta - alpha) * w
            - 2 * beta * w**2
        )
        / d
        - b * (2 * alpha * w + 3 * beta * w**2) * ep
        - H * (D(r) * d - x * r) * w
        - r * d * ep
        - D(t) * d
        + 2 * x * t
        - t * w
    )


def params(file):
    with Path(file).open("w") as out:
        out.write(
            f"constexpr int size={n+1}, blocks={2*len(bands)-3}, degree={degree}, width={width};\n"
        )
        out.write(f"const I clampBound={pair(b*R(51,10))};\n")
        out.write(
            f"const I phaseBand=I({pair(b*(bands[-2]-1))}.l,{pair(b*(bands[-1]-1))}.h);\n"
        )
        out.write(f"const double ceiling={pair(ceiling)}.h;\n")


def main():
    identities()
    jacobi_identities()
    dat = Path(__file__).with_name(f"order_{n}_coefficients.txt")
    rows = dat.read_text().strip().split("\n\n")
    raws = [[R(int(q), 10**8) for q in row.split()] for row in rows]
    assert len(raws) == len(bands) - 1
    assert all(len(row) == mo * (n + 1) * (n + 4) + n for row in raws)
    with tempfile.TemporaryDirectory(prefix=f"order-{n}-") as directory:
        work = Path(directory)
        params(work / "parameters.inc")
        generate(work / "matrix.inc", raws)
        source = Path(__file__).with_suffix(".cpp")
        shutil.copyfile(source, work / source.name)
        print(
            f"Order {n} identities, bounds and exact coefficient conversion verified.",
            flush=True,
        )
        exe = work / "order-higher"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-fno-fast-math",
                "-ffp-contract=off",
                "-Wall",
                "-Wextra",
                "-Werror",
                source.name,
                "-o",
                str(exe),
            ],
            check=True,
            cwd=work,
        )
        subprocess.run([str(exe)], check=True, cwd=work)


if __name__ == "__main__":
    main()
