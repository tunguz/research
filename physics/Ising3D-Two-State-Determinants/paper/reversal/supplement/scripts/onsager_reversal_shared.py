"""Exact resonance coordinates in the unit-trace pole problem.

Map the ordinary trace polynomials to u,x,r,b,i and check the projective
equations over the algebraic closure of F3.
"""

from math import comb

import sympy as sp
from flint import fmpz_mpoly_ctx

from scripts.pressure import target

S = fmpz_mpoly_ctx.get(("u", "x", "r", "b", "i"))


def reduced_rows(walks, stop=34):
    # Evaluate T_n on the five parameters of the displayed shared triple.
    u, x, r, b, i = S.gens()
    out = {}
    for n in range(4, stop + 1, 2):
        p = walks[n]
        f = p.context().from_dict({m: c for m, c in p.to_dict().items() if not m[4]})
        out[n] = f.compose(
            u + x, b, r, u * x - 2 * r**2, S.constant(0), (x + 2 * r) * b - i, 2 * r * x, i
        )
    return out


def verify_d_chart(V):
    """Set ux=1 and t=x."""
    E, t, R, y, I = S.gens()

    def check(f, w, d, form):
        # Weights may be strict using tuple (weight,True).
        for m, c in (f - form).to_dict().items():
            strict = any(e and isinstance(h, tuple) for e, h in zip(m, w))
            v = sum(int(e) * (h[0] if isinstance(h, tuple) else h) for e, h in zip(m, w))
            assert v >= d and (v > d or strict or int(c) % 3 == 0), (d, v, m, c, w)

    def transform(V):
        # u=1/t, x=t, b=Et. Start with r=b²R and i=b²I.
        H = {}
        for n, f in V.items():
            if n < 4:
                continue
            D = {}
            for (U, X, r, B, j), c in f.to_dict().items():
                U, X, r, B, j = map(int, (U, X, r, B, j))
                k = B + 2 * r + 2 * j - 4
                assert k >= 0 and k + X >= U and B + X >= U
                m = (k, k + X - U, r, 0, j)
                D[m] = D.get(m, 0) + int(c)
            H[n] = S.from_dict(D)

        # Let q=min(v(r),v(i),2v(b)). For h=r+j≤2,
        # each term in the *unscaled* row has v≥h*q+(2−h)*2v(b).
        # Others have v>2q. Equality at h≤2 requires k+X-U=0
        # since v(t)>0. k>0 gives an E-power.
        def lead(n):
            return S.from_dict(
                {m: c for m, c in H[n].to_dict().items() if m[2] + m[4] <= 2 and m[1] == 0}
            )

        # Terms with j+R<2 carry an implicit factor (scaled b²)^(2-j-R).
        for n, f in (
            (4, -8 * R**2 + 4 + 8 * I**2),
            (6, 0),
            (8, 2 * E**2 * I**2 + E * I + 2 * R**2),
            (10, E**2 * I**2 + R**2 + 2 * I**2),
            (14, E**2 * I**2 + E * I + 2 * R**2),
        ):
            assert all(int(c) % 3 == 0 for c in (lead(n) - f).to_dict().values()), (n, lead(n) - f)
        # L6 forces yV4 zero at weight 2q, then T8−T14 forces E²I²=0.
        # Thus R=I=0 at that scale by T8,T10. Hence q=2v(b), b≠0,
        # v(y)>0 and the ratios R,I are nonunits. Now recenter I.
        H = {n: f.compose(E, t, R, y, I + 2 * E * t * R) for n, f in H.items()}
        Z = target()
        return {n: f - Z[n // 2 - 2] * H[4] * y ** (n // 2 - 2) for n, f in H.items() if n > 4}

    L = transform({n: f for n, f in V.items() if n <= 22})
    # E unit. First h=min(v(I),2v(R),16T), T=v(t).
    # If h<16T, measure valuations in units of h/16.
    check(L[6] + 44 * y, (0, (1, 1), 8, (0, 1), 16), 2, 0)
    # Thus v(y)>2, and these two rows force EI and R² zero at weight 16.
    w = (0, (1, 1), 8, (2, 1), 16)
    check(L[20], w, 16, 640 * E * I - 40 * R**2)
    check(L[22], w, 16, 792 * E * I - 44 * R**2)
    # Now h=16T. Measure valuations in units of T.
    check(L[6] + 44 * y, (0, 1, 8, (0, 1), 16), 2, 32 * E**2 * t**2)
    w = (0, 1, 8, 2, 16)
    check(L[6], w, 2, y - E**2 * t**2)
    check(L[8], w, 4, 2 * E**2 * t**4 + y**2)
    check(L[14], w, 10, 2 * E**10 * t**10 + (2 * E**9 + E**7 + E**2) * t**10 + y**5)
    # y/t²=E², E²=1 and row 14 has nonzero residue.
    # E nonunit. h=min(v(EI),2v(I),2v(R),6T), so use h=6.
    for U, J in (((0, 1), 6), (3, 3)):
        w = (U, 1, 3, (0, 1), J)
        check(L[6] + 44 * y, w, 2, 0)
        # y>2.
        w = (U, 1, 3, (2, 1), J)
        check(L[20], w, 6, 640 * E * I - 40 * R**2 + 360 * I**2)
        check(L[22], w, 6, 792 * E * I - 44 * R**2 + 440 * I**2)
        check(L[10], w, 6, 120 * E * I - 20 * R**2 + 80 * I**2 + 40 * t**6)
    # If h<6T the t^6 term disappears at the scale.
    # The two high rows imply EI=R²=I² in grade h.
    # At least one nonzero -> v(E)=v(I)=v(R)=h/2.
    check(
        110 * L[16] - 264 * L[20] + 160 * L[22], (3, (1, 1), 3, (2, 1), 3), 12, 161920 * E**2 * I**2
    )
    # Thus h=6T, when L10 contradicts the two higher rows.
    return True


def verify_e_chart(V):
    """Set ub=1 and t=b with d=ux a nonunit."""
    S = fmpz_mpoly_ctx.get(("t", "d", "r", "j", "y"))
    t, d, r, j, y = S.gens()

    def transform(poly):
        """Set u=1/t, x=dt, b=t, i=j+2tr. Keep weight <=12."""
        out = {}
        for (U, X, R, B, I), c in poly.to_dict().items():
            U, X, R, B, I = map(int, (U, X, R, B, I))
            if X + B < U:
                raise ArithmeticError("negative power of t")
            for k in range(I + 1):
                ex = X + B - U + I - k
                rr = R + I - k
                if ex + 3 * rr + 6 * k > 12:
                    break
                key = ex, X, rr, k, 0
                out[key] = out.get(key, 0) + int(c) * comb(I, k) * 2 ** (I - k)
        return S.from_dict(out)

    def check(f, expected, mask=12, residue=False):
        got = {}
        for m, c in f.to_dict().items():
            if m[0] + 3 * m[2] + 6 * m[3] > mask:
                continue
            if residue:
                if m[1]:
                    continue
                c = int(c) % 3
            got[m] = c
        if S.from_dict(got) != expected:
            raise ArithmeticError("unexpected filtered trace")

    P = {n: transform(V[n]) for n in range(4, 35, 2)}
    check(P[4], 4 * t**4, 4)
    check(P[6], 12 * t**6 * d**2 + 32 * t**6 - 12 * d**2 * r**2, 6)
    check(
        P[8],
        -16 * d**3 * r**2
        + 24 * t**8 * d**4
        + 176 * t**8 * d**2
        + 384 * t**8 * d
        + 180 * t**8
        + 64 * t**2 * d * j
        - 64 * t**2 * r**2,
        8,
    )
    check(P[10], -20 * d**4 * r**2 + 120 * t**2 * d**2 * j - 240 * t**2 * d * r**2, 8)
    for _ in range(6):
        P = {n: P[n] - d * P[n - 2] for n in P if n - 2 in P}
    # At weight twelve, check the D-independent part over Z before reduction.
    for n, exact, reduced in [
        (24, 960 * r**4 + 288 * j**2, 0),
        (26, -1248 * r**2 * j, 0),
        (28, 1344 * r**4 + 392 * j**2, 2 * j**2),
        (30, -1680 * r**2 * j, 0),
        (32, 1792 * r**4 + 512 * j**2, r**4 + 2 * j**2),
        (34, -2176 * r**2 * j, 2 * r**2 * j),
    ]:
        check(P[n], 0, 11)
        if P[n].subs({"d": 0}) != exact:
            raise ArithmeticError(f"unexpected integer coefficients at order {n}")
        check(P[n], reduced, residue=True)
    z = target()
    for n, expected in [
        (24, 2 * d**6 + 2 * d**3 * y**3),
        (26, 2 * d**6 + d**3 * y**3 + 2 * y**6),
        (28, 2 * d**3 * y**3 + y**6),
    ]:
        f = sum(comb(6, k) * (-d) ** (6 - k) * y**k * z[n // 2 - 8 + k] for k in range(7))
        got = S.from_dict({m: int(c) % 3 for m, c in f.to_dict().items()})
        if got != expected:
            raise ArithmeticError("unexpected target")
    return True


def check_residue(V):
    """The limit 1/u = 0 at the new scale."""
    W = {}
    for n in range(4, 35, 2):
        W[n] = {}
        for powers, c in V[n].to_dict().items():
            u, x, r, b, i = map(int, powers)
            if u + x + r + b + 2 * i != n or b < r % 2 or u > x + b - r % 2:
                raise ArithmeticError("unexpected monomial in resonance coordinates")
            if u == x + b:
                W[n][u, x, r, b, i] = int(c)

    D, E, R = sp.symbols("D E R")
    z = dict(zip(range(4, 29, 2), target(), strict=True))

    def make(n, q):
        f = 0
        for (u, x, h, b, j), c in W[n].items():
            if u == x + b and c % 3:
                assert h % 2 == 0
                f += c * D**x * E**b * (1 if q == 0 else R) ** (h // 2) * (-q) ** j
        p = sp.Poly(f - q * z[n], D, E, R, modulus=3)
        if n % 6 == 0:
            assert all(max(m0 % 3 for m0 in m) == 0 for m, c in p.terms())
            p = sp.Poly.from_dict(
                {tuple(h // 3 for h in m): c for m, c in p.terms()}, D, E, R, modulus=3
            )
        return p.as_expr()

    for q in 0, 1, 2:
        assert make(6, q) == 0
        if q == 0:
            assert [make(n, q) for n in (8, 10, 12)] == [
                -(D**3) + E**2,
                D**4 + D**3 - D * E**2,
                D - E - 1,
            ]
        else:
            G = sp.groebner(
                [make(n, q) for n in (4, 8, 10, 12)], D, E, R, order="grevlex", modulus=3
            )
            assert list(G) == (
                [R**2 - 1, D, E - 1] if q == 1 else [R**2 - R - 1, D - R, E - 1]
            )
            assert G.reduce(make(14, q))[1] == (-R if q == 1 else R - 1)
    print("Residue checks at 1/u=0 passed")


def verify(walks):
    V = reduced_rows(walks)
    check_residue(V)
    verify_d_chart(V)
    verify_e_chart(V)
    print("Both shared-eigenvalue charts passed")
