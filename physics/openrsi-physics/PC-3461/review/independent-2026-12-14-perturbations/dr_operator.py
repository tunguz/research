"""Durkee-Reall gravitational angular operator (arXiv:1012.4805, eq. (2.20)) on a biaxial section.

Everything is derived by SymPy from the coordinate metric of the horizon section

    gamma = dx^2/A + P (dphi1 + w dphi2)^2 + (A/P) dphi2^2,      A = Q/G,   L^2 = G,   |k|^2 = P,

with Christoffel symbols and curvature computed from gamma itself. Nothing is taken from the
frame formulas in research/spectrum. The paper's operator, multiplied by the weight L^4 of the
inner product (2.23) and with the Laplacian integrated by parts once, gives the Hermitian form

    N(V, Y) = int  G^3 <grad V, grad Y> + G^2 (6 - (k.m)^2 - 4 |k|^2/G - 2 Lambda G) <V, Y>
                 + 2 G^3 V^{mn} (R_{mr} + R g_{mr}) Y^r_n - 2 G^3 V^{mn} R_{m r n s} Y^{rs}
                 + G^2 V^{mn} [ -(dk)_{mr} - (2/G)(dG ^ k)_{mr} ] Y^r_n
                 + G^2 V^{mn} [ 2 b_m div(Y)_n - 2 b_r nabla_m Y^r_n ],        b = k - dG,

and the mass  int G^2 <V, Y>.  Here d = 5 and Lambda = -1 (Ric = -g in five dimensions).

The unknown is written in a helicity basis about the fibre direction e1:

    Y = exp(i p1 phi1 + i p2 phi2) * sum_h u_h(x) E_h,    h = 2, 1, 0, -1, -2.

coefficient_matrices() returns callables for the four 5x5 blocks M2, M1a, M1b, M0 of

    integrand = vb'^T M2 u' + vb'^T M1a u + vb^T M1b u' + vb^T M0 u,      vb = conj(v).
"""
import sympy as sp

x = sp.Symbol('x', real=True)
p1, p2 = sp.symbols('p1 p2', real=True)
sk = sp.Symbol('sk', real=True)          # sign of k = sk d/dphi1
Af, Pf, wf, Gf = [sp.Function(n, real=True)(x) for n in ('A', 'P', 'w', 'G')]
BG = sp.symbols('A0 A1 A2 P0 P1 P2 w0 w1 w2 G0 G1', real=True)
A0, A1, A2, P0, P1, P2, w0, w1, w2, G0, G1 = BG
HEL = (2, 1, 0, -1, -2)


def _to_symbols(e):
    rep = [(sp.Derivative(Af, (x, 2)), A2), (sp.Derivative(Pf, (x, 2)), P2), (sp.Derivative(wf, (x, 2)), w2),
           (sp.Derivative(Af, x), A1), (sp.Derivative(Pf, x), P1), (sp.Derivative(wf, x), w1),
           (sp.Derivative(Gf, x), G1), (Af, A0), (Pf, P0), (wf, w0), (Gf, G0)]
    return e.subs(rep)


def build():
    g = sp.Matrix([[1/Af, 0, 0], [0, Pf, Pf*wf], [0, Pf*wf, Pf*wf**2 + Af/Pf]])
    gi = sp.Matrix([[Af, 0, 0], [0, 1/Pf + wf**2*Pf/Af, -wf*Pf/Af], [0, -wf*Pf/Af, Pf/Af]])
    assert (g*gi).applyfunc(sp.simplify) == sp.eye(3)
    dg = [g.diff(x), sp.zeros(3), sp.zeros(3)]            # dg[r][m, n] = d_r g_mn

    # Christoffel symbols Gam[s][m, n] = Gamma^s_{mn}
    Gam = []
    for s in range(3):
        M = sp.zeros(3)
        for m in range(3):
            for n in range(3):
                M[m, n] = sum(gi[s, l]*(dg[m][l, n] + dg[n][l, m] - dg[l][m, n]) for l in range(3))/2
        Gam.append(M)

    # Riemann R^r_{s m n} = d_m Gam^r_{n s} - d_n Gam^r_{m s} + Gam^r_{m l} Gam^l_{n s} - Gam^r_{n l} Gam^l_{m s}
    def dcoord(e, m):
        return sp.diff(e, x) if m == 0 else 0
    Riem = [[[[dcoord(Gam[r][n, s], m) - dcoord(Gam[r][m, s], n)
               + sum(Gam[r][m, l]*Gam[l][n, s] - Gam[r][n, l]*Gam[l][m, s] for l in range(3))
               for n in range(3)] for m in range(3)] for s in range(3)] for r in range(3)]
    Rlow = [[[[sum(g[r, a]*Riem[a][s][m][n] for a in range(3)) for n in range(3)] for m in range(3)]
             for s in range(3)] for r in range(3)]                      # R_{r s m n}
    Ric = sp.Matrix(3, 3, lambda s, n: sum(Riem[r][s][r][n] for r in range(3)))
    Rs = sum(gi[m, n]*Ric[m, n] for m in range(3) for n in range(3))

    # coframe and helicity basis
    e0 = sp.Matrix([1/sp.sqrt(Af), 0, 0])
    e1 = sp.Matrix([0, sp.sqrt(Pf), sp.sqrt(Pf)*wf])
    e2 = sp.Matrix([0, 0, sp.sqrt(Af/Pf)])
    zp, zm = (e0 + sp.I*e2)/sp.sqrt(2), (e0 - sp.I*e2)/sp.sqrt(2)
    basis = {2: zp*zp.T, -2: zm*zm.T,
             1: (zp*e1.T + e1*zp.T)/sp.sqrt(2), -1: (zm*e1.T + e1*zm.T)/sp.sqrt(2),
             0: (-e0*e0.T + 2*e1*e1.T - e2*e2.T)/sp.sqrt(6)}

    kvec = sp.Matrix([0, sk, 0])
    klow = g*kvec                                           # k_m
    dG = sp.Matrix([sp.diff(Gf, x), 0, 0])
    beta = klow - dG
    dk = sp.Matrix(3, 3, lambda m, n: dcoord(klow[n], m) - dcoord(klow[m], n))
    dGk = sp.Matrix(3, 3, lambda m, n: dG[m]*klow[n] - klow[m]*dG[n])
    Cm = -dk - 2*dGk/Gf
    kappa = sk*p1
    c0 = 6 - kappa**2 - 4*Pf/Gf + 2*Gf

    def nabla(Y, dY):
        """nabla_r Y_mn as a list over r of 3x3 matrices."""
        out = []
        for r in range(3):
            M = dY[r].copy()
            for m in range(3):
                for n in range(3):
                    M[m, n] -= sum(Gam[s][r, m]*Y[s, n] + Gam[s][r, n]*Y[m, s] for s in range(3))
            out.append(M)
        return out

    def field(h, slot, sign):
        """Basis tensor and its coordinate derivatives. slot 0: coefficient 1; slot 1: coefficient derivative 1.
        sign = +1 for Y (phase exp(+i p.phi)), -1 for the conjugate tensor (basis conjugated)."""
        B = basis[h] if sign > 0 else basis[-h]
        ph = [0, sign*sp.I*p1, sign*sp.I*p2]
        if slot == 0:
            Y = B
            dY = [B.diff(x), ph[1]*B, ph[2]*B]
        else:                       # only the x-derivative of the coefficient survives
            Y = sp.zeros(3)
            dY = [B, sp.zeros(3), sp.zeros(3)]
        return Y, nabla(Y, dY)

    def integrand(V, DV, Y, DY):
        Vup = gi*V*gi                                       # V^{mn}
        t1 = Gf**3*sum(gi[r, s]*(gi*DV[r]*gi*DY[s].T).trace() for r in range(3) for s in range(3))
        t2 = Gf**2*c0*(Vup*Y.T).trace()
        Ymix = gi*Y                                         # Y^r_n
        Yup = gi*Y*gi
        t3 = 2*Gf**3*(Vup*((Ric + Rs*g)*Ymix).T).trace()
        t3 -= 2*Gf**3*sum(Vup[m, n]*Rlow[m][r][n][s]*Yup[r, s]
                          for m in range(3) for n in range(3) for r in range(3) for s in range(3))
        t4 = Gf**2*(Vup*(Cm*Ymix).T).trace()
        div = sp.Matrix([sum(gi[r, s]*DY[r][s, n] for r in range(3) for s in range(3)) for n in range(3)])
        # b_r nabla_m Y^r_n = b^s nabla_m Y_{s n}
        bup = gi*beta
        X1 = beta*div.T                                     # b_m div_n
        X2 = sp.Matrix(3, 3, lambda m, n: sum(bup[s]*DY[m][s, n] for s in range(3)))
        t5 = Gf**2*(Vup*(2*X1 - 2*X2).T).trace()
        return t1 + t2 + t3 + t4 + t5

    blocks = {}
    cache_V = {(h, s): field(h, s, -1) for h in HEL for s in (0, 1)}
    cache_Y = {(h, s): field(h, s, +1) for h in HEL for s in (0, 1)}
    for sv in (0, 1):
        for sy in (0, 1):
            M = sp.zeros(5)
            for i, hv in enumerate(HEL):
                for j, hy in enumerate(HEL):
                    V, DV = cache_V[(hv, sv)]
                    Y, DY = cache_Y[(hy, sy)]
                    M[i, j] = _to_symbols(integrand(V, DV, Y, DY))
            blocks[(sv, sy)] = M
    return blocks


def coefficient_matrices():
    blocks = build()
    args = BG + (p1, p2, sk)
    fn = {key: sp.lambdify(args, list(M), 'numpy', cse=True) for key, M in blocks.items()}   # 25 entries, row-major
    return fn, blocks


if __name__ == '__main__':
    import time
    t0 = time.time()
    fn, blocks = coefficient_matrices()
    print('built in %.1f s' % (time.time() - t0))
    print('M2 block (should be G^3 A times the identity):')
    sp.pprint(blocks[(1, 1)].applyfunc(sp.simplify))
