"""Propose and cross-check five rational constraint rows.

Coordinates (τ, ψ, μ, φ, y), with P = dQ/d(log y). Each basis vector of
(Q,P) supplies the 2-jet of h at an arbitrary radius via the physical ODE.
The output checks use a five-dimensional coordinate contraction of the
variation of Ric+4g. Lean checks the generated inputs separately.
"""

from functools import lru_cache
from itertools import product
import sympy as S
from sympy.polys.fields import field

import check_lean_junction as junction
import reduce
import lean_physical as ph

K, y, w, m = field("r,w,m", S.QQ)
zero = K.zero
half = S.Rational(1, 2)
idx = range(5)
tangent = range(4)


def convert(a):
    return K.from_expr(a.subs({reduce.y: ph.r, junction.mu: S.Symbol("m")}))


def metric():
    g = S.diag(junction.angular_matrix(None), reduce.N2 / reduce.y**2)
    gi = g.inv()
    return tuple(
        {(i, j): convert(a[i, j]) for i, j in product(idx, repeat=2)} for a in [g, gi]
    )


def basis():
    h = junction.angular_matrix(reduce.q)
    return {
        (i, j, t): convert(h[i, j].diff(reduce.q[t])) if i < 4 and j < 4 else zero
        for i, j, t in product(idx, idx, range(10))
    }


def delta(g, gi, hh, evo, t):
    def pd(l, a):
        if not a:
            return zero
        if l == 2:
            return a.diff(m)
        if l == 4:
            return a.diff(y)
        return zero

    def h(i, j):
        return hh[i, j, t] if t < 10 else zero

    @lru_cache(None)
    def dh(l, i, j):
        if l == 0:
            return w * h(i, j)
        out = pd(l, h(i, j))
        if l == 4 and t >= 10:
            out += hh[i, j, t - 10] / y
        return out

    @lru_cache(None)
    def ddh(a, l, i, j):
        if a == 0:
            return w * dh(l, i, j)
        if a != 4:
            return pd(a, dh(l, i, j))
        if l == 0:
            return w * dh(4, i, j)
        if l != 4:
            return pd(l, dh(4, i, j))
        out = pd(4, dh(4, i, j))
        if t >= 10:
            out += pd(4, hh[i, j, t - 10]) / y
        for u in range(10):
            if hh[i, j, u] and evo[u, t]:
                out += hh[i, j, u] * evo[u, t] / y**2
        return out

    @lru_cache(None)
    def ch(i, j, k):
        return (
            sum(
                (
                    gi[i, r] * (pd(j, g[r, k]) + pd(k, g[r, j]) - pd(r, g[j, k]))
                    for r in idx
                    if gi[i, r]
                ),
                zero,
            )
            / 2
        )

    @lru_cache(None)
    def variation(r, j, k):
        return (dh(j, r, k) + dh(k, r, j) - dh(r, j, k)) / 2 - sum(
            (h(r, l) * ch(l, j, k) for l in idx if h(r, l)), zero
        )

    @lru_cache(None)
    def dc(i, j, k):
        return sum((gi[i, r] * variation(r, j, k) for r in idx if gi[i, r]), zero)

    @lru_cache(None)
    def ddc(a, i, j, k):
        if a == 0:
            return w * dc(i, j, k)
        if a != 4:
            return pd(a, dc(i, j, k))
        out = zero
        for r in idx:
            if gi[i, r]:
                dv = (ddh(a, j, r, k) + ddh(a, k, r, j) - ddh(a, r, j, k)) / 2 - sum(
                    (
                        dh(a, r, l) * ch(l, j, k) + h(r, l) * pd(a, ch(l, j, k))
                        for l in idx
                        if h(r, l) or dh(a, r, l)
                    ),
                    zero,
                )
                out += gi[i, r] * dv + pd(a, gi[i, r]) * variation(r, j, k)
        return out

    def F(i, j):
        out = 4 * h(i, j)
        for k in idx:
            out += ddc(k, k, i, j) - ddc(j, k, i, k)
            for l in idx:
                for a, b, c, d, e, u, sign in [
                    (k, k, l, l, i, j, 1),
                    (l, i, j, k, k, l, 1),
                    (k, j, l, l, i, k, -1),
                    (l, i, k, k, j, l, -1),
                ]:
                    if ch(a, b, c):
                        out += sign * ch(a, b, c) * dc(d, e, u)
        return out

    return F


def compute():
    g, gi = metric()
    hh = basis()
    mat = ph.physical()
    evo = {
        (i, j): K.from_expr(mat[10 + i, j]) for i, j in product(range(10), range(20))
    }
    C = S.zeros(5, 20)
    Y = 4 * (1 - 3 * m**2)
    N2 = g[4, 4] * y**2
    for t in range(20):
        F = delta(g, gi, hh, evo, t)
        mixed = [F(4, i) for i in tangent]
        normal = F(4, 4)
        h = [2 * y * v.subs(m, half) for v in mixed] + [
            -6 * y**2 * normal.subs(m, half)
        ]
        for i in idx:
            C[i, t] = h[i].as_expr()
        expected = [
            Y * h[0],
            Y * h[1],
            2 * m * h[2],
            m * Y * h[1] / 2 + 8 * m * (1 - m**2) * (h[3] - h[1] / 4) / 3,
        ]
        for i in tangent:
            assert 2 * y * mixed[i] == expected[i], (t, i)
            assert F(i, 4) == mixed[i], (t, i, 4)
        assert 6 * y**2 * normal == -Y * h[4], t
        for i in tangent:
            for j in tangent:
                assert 12 * N2 * F(i, j) == Y * h[4] * g[i, j], (t, i, j)
        print("tensor column", t, "ok", flush=True)
    known = (
        junction.literal("EvansConstraints.lean", "constraintValues")
        .row_join(junction.literal("EvansJunction.lean", "constraints"))
        .subs(reduce.lam, ph.w)
    )
    assert all(S.cancel(v) == 0 for v in C.subs(ph.r, 1) - known)
    return C


def emit(C):
    code = """import EvansRational

/-! Constraint rows in the order (τ, ψ, μ, φ, normal) at μ=1/2.
The first four correspond to 2y F_yi, and the fifth to −6y² F_yy,
for F = δ(Ric+4g) with the tangential evolution equations imposed.
Generated by lean_curvature.py. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol

"""
    code += ph.table("codazzi", C)
    code += """theorem codazzi_radial : ∀ i j, (codazzi i j).radial := by decide +kernel
#print axioms codazzi_radial
end PC3461.Evans.Symbol
"""
    path = ph.LEAN / "EvansCodazziData.lean"
    if not path.exists() or path.read_text() != code:
        path.write_text(code)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    emit(compute())
