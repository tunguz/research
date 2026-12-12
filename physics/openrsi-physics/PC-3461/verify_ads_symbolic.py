"""Independent axis, curvature and branch identities for ADS_VERIFICATION.md."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

import sympy as sp


def zero(expr, label):
    for v in expr if isinstance(expr, sp.MatrixBase) else [expr]:
        residual = sp.cancel(v)
        if residual != 0:
            raise ArithmeticError(f"{label} has residual {residual}")


def axis():
    x, g, p, R, a, b, d, K = sp.symbols("x g p R a b d K")
    # Q=x*a. The other two entries of x*V are the two fluxes.
    H = p/g - 2 + 2*g
    J = K/(g*p**2) - p/g + 2*g
    rate = {x: 1, g: g*b/a, p: p*d/a, R: -2 + 6*g,
            a: (R-a)/x, b: (H-b)/x, d: (J-d)/x}

    def dx(f):
        return sp.cancel(sum(sp.diff(f, v)*r for v, r in rate.items()))

    Q = x*a
    zero(dx(Q)-R, "first average")
    zero(dx(dx(Q))+2-6*g, "acceleration")
    zero(dx(Q*dx(g)/g)-H, "warp flux")
    zero(dx(Q*dx(p)/p)-J, "angular flux")
    zero(dx(Q/R**2)-(1-2*Q*dx(R)/R**2)/R, "reciprocal time")
    print("PASS  three path averages, both fluxes, acceleration and reciprocal time")
    # At zero, parameter derivatives in the last four rows are identity.
    T = sp.eye(5)
    T[:, 0] = sp.Matrix([1/R, g*H/R, p*J/R, 0, 0])
    zero(T.det()-1/R, "joint section Jacobian")
    zero(T.inv()[:, 0]-sp.Matrix([R, -g*H, -p*J, 0, 0]), "initial inverse slope")
    print("PASS  joint section determinant and first column of the inverse")


def curvature():
    # Use the affine frame (ell,n,partial_x,partial_phi,partial_psi) at
    # arbitrary base radius r0. The coefficients of the 2-jets are free.
    # Set v=V, r=r0+N/g, phi=Phi-r0*V. At X=N=0 the null pair has
    # ell=partial_v-r0*partial_phi+c*r0^2*partial_r/2. The last radial
    # term is implemented by r=r0+N/g+c*r0^2*V/2 in all derivatives.
    V, N, X, phi, psi, r0, c, k = sp.symbols("V N X phi psi r0 c k")
    g, p, a, w = sp.symbols("g p a w", nonzero=True)
    dw = sp.Symbol("w1")

    def jet(u):
        return u + X*sp.Symbol(f"{u}1") + X**2*sp.Symbol(f"{u}2")/2

    G, P, A, W = map(jet, (g, p, a, w))
    coords = (V, N, X, phi, psi)
    vecs = sp.eye(5).columnspace()
    dv, dn, dx, da, db = vecs
    r = r0 + N/g + c*r0**2*V/2
    dr = dn/g + c*r0**2*dv/2
    theta = da + W*db + (r-r0)*dv
    metric = (G*(dv*dr.T + dr*dv.T - c*r**2*dv*dv.T)
              + dx*dx.T/A + P*theta*theta.T + A/P*db*db.T)
    point = {X: 0, N: 0, V: 0}
    m = metric.subs(point)
    zero(m[:2, :2]-sp.Matrix([[0, 1], [1, 0]]), "null Gram block")
    zero(m[:2, 2:], "orthogonal split")
    inv = m.inv().applyfunc(sp.cancel)
    idx = range(5)

    @lru_cache(None)
    def d(i, j, *args):
        return sp.diff(metric[i, j], *(coords[t] for t in args)).subs(point)

    @lru_cache(None)
    def lower(i, j):
        return sp.Matrix([(d(m, i, j)+d(m, j, i)-d(i, j, m))/2 for m in idx])

    @lru_cache(None)
    def R(i, j, b, t):
        dd = (d(i, t, j, b)+d(j, b, i, t)-d(i, b, j, t)-d(j, t, i, b))/2
        return sp.cancel(dd + (lower(i, t).T*inv*lower(j, b))[0]
                         - (lower(i, b).T*inv*lower(j, t))[0])

    pairs = list(combinations(idx, 2))
    weight = (1, -1, 0, 0, 0)
    for (i, j), (b, t) in product(pairs, repeat=2):
        v = R(i, j, b, t)
        zero((weight[i]+weight[j]+weight[b]+weight[t])*v, "boost weights")
        zero(v-R(b, t, i, j), "curvature pair symmetry")
        zero(v+R(i, b, t, j)+R(i, t, j, b), "Bianchi")
    print("PASS  arbitrary radius and free metric jets, 100 bivector entries, boost invariance and Bianchi")
    form = [0, 0, 0, P/G, P*W/G]
    for i, j in combinations(range(2, 5), 2):
        curl = (sp.diff(form[j], coords[i])-sp.diff(form[i], coords[j])).subs(point)
        zero(R(0, 1, i, j)-curl/2, "normal connection")
    twist = R(0, 1, 2, 4)-w*R(0, 1, 2, 3)
    zero(twist.subs(dw, k/(g*p**2))-k/(2*g**2*p), "mixed twist")
    print("PASS  all vertical curl entries and mixed twist k/(2 G^2 P) in the Lean frame")


def main():
    axis()
    curvature()
    sys.stdout.flush()
    for name in ("check_flow.py", "check_negative_matching.py", "check_spacetime_flow.py",
                 "verify_ads_branches.py"):
        subprocess.run([sys.executable, "-B", str(Path(__file__).with_name(name))], check=True)


if __name__ == "__main__":
    main()
