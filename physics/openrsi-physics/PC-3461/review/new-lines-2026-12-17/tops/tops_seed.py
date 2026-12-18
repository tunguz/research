"""Order tops, part 1: the centre data of the radial phase at the resonances, predicted from the bifurcation sheet.

FLOATING POINT check of a WRITTEN ARGUMENT (README section 3).  For each resonance K_n (n = 0..NMAX):

  * the sheet tangent at the homogeneous seed, in exact rationals (sympy), on [-1,1]:
      tilt       g1 = x,                          q1 = x^3 - x
      transverse g1 = z + a P_l   (odd n, l even), q1 = Dirichlet(6 g1), z = mean change of BRANCH_TOPOLOGY (10)
                 g1 = P_l         (even n, l odd), q1 = Dirichlet(6 g1)
    and its first-order axis data (G(-1), P(-1)) with P = r G' + 2 G (1 - G), r = Q'(-1);
  * the angular constant on the sheet, from the axis identity K = 2 g P [r^2 G''(-1) + 2(1-g)(P - g)]:
      odd n  : the first derivative K_eps along the transverse tangent (and the check K_eps = K_hom'(m) z);
      even n : the quadratic form of K on the tangent plane, from BRANCH_TOPOLOGY's even_quadratic (copied);
  * the slope dTheta_c/dK of the Jacobi formula of the radial-phase README section 4.1 (mpmath);
  * the scaled frame of the hand-over study, A = A_hom + J X, J = [[0, gam^1.5], [gam^2, -2 gam^1.5]].

Predictions (intrinsic up to the factor dTheta_c/dK, see README section 3.2):
  odd n : g_across = - Theta_c'(K_n) K_eps / (nhat . Y_eps),   Y_eps = J^-1 (A_eps - c'(K_n) K_eps),
          nhat the unit normal of the affine locus in X, oriented like grad d0 (rp_centre.py);
  even n: H = - Theta_c'(K_n) M^-T (D^2 K) M^-1,  M = [Y_tilt, Y_transverse].
Compared with rp_centre_f0.50.txt of the radial-phase study (path given as argument).

Run: python3 tops_seed.py RP_CENTRE_FILE NMAX SCRATCH/seed.npy > tops_seed.txt   (the npy is read by tops_aplane.py, tops_rays.py)
"""
import math
import sys

import mpmath as mp
import numpy as np
import sympy as sp

R = sp.Rational
x = sp.Symbol("x")
A = 1 - x**2


def integral(poly):
    return sum(c*R(2, j + 1) for (j,), c in sp.Poly(poly, x).terms() if j % 2 == 0)


def primitive(f):
    return sp.Poly(f, x).integrate().as_expr()


def dirichlet(f):
    v = primitive(primitive(f))
    return sp.expand(v - (1 + x)*v.subs(x, 1)/2 - (1 - x)*v.subs(x, -1)/2)


def mode_change(g, q, w):
    return sp.expand(q*w.diff(x, 2) + 4*q.diff(x)*w.diff(x) + 28*g*w)


def axis_K(G, Q):
    g, gp, gpp = (G.diff(x, j).subs(x, -1) for j in range(3))
    r = Q.diff(x).subs(x, -1)
    p = r*gp + 2*g*(1 - g)
    return sp.expand(2*g*p*(r**2*gpp + 2*(1 - g)*(p - g))), g, p


def seed_constants(n):
    l = n + 3
    lam = sp.Integer(l*(l + 1))
    b = 10/(3*lam - 8)
    m = (1 - b)/3
    return l, lam, b, m


def odd_sheet(n):
    """First-order sheet data at an odd seed (BRANCH_TOPOLOGY (9)-(10))."""
    l, lam, b, m = seed_constants(n)
    p = sp.legendre(l, x)
    d = [p.diff(x, i) for i in range(6)]
    a = m/d[3].subs(x, -1)
    z = sp.Symbol("z")
    dg = z + a*p
    dq = -3*z*A + 6*a*A**2*d[2]/(lam*(lam - 2))
    assert sp.expand(dq.diff(x, 2) - 6*dg) == 0
    proj = integral(A**3*d[3]*(dq*d[5] + 4*dq.diff(x)*d[4] + 28*dg*d[3]))
    zval, = sp.solve(proj, z)
    dg = dg.subs(z, zval)
    dq = sp.expand(dq.subs(z, zval))
    e = sp.Symbol("e")
    K, g, P = axis_K(m + e*dg, b*A + e*dq)
    K0 = K.coeff(e, 0)
    Ke = K.coeff(e, 1)
    mm = sp.Symbol("mm")
    Khom = 8*mm**3*(1 - mm)**2*(1 - 2*mm)
    assert sp.simplify(Ke - Khom.diff(mm).subs(mm, m)*zval) == 0, "K_eps = K_hom'(m) z"
    assert sp.simplify(K0 - Khom.subs(mm, m)) == 0
    dG = sp.expand(g).coeff(e, 1)
    dP = sp.expand(p_ := P).coeff(e, 1)
    return dict(z=zval, a=a, Ke=Ke, dG=dG, dP=dP)


def even_sheet(n):
    """Quadratic form of K on the tangent plane at an even seed (BRANCH_TOPOLOGY even_quadratic, copied)."""
    a, z, t = sp.symbols("a z t")
    l, lam, b, m = seed_constants(n)
    leg = sp.legendre(n + 3, x)
    w = sp.expand(leg.diff(x, 3)/m)
    g1 = a*x + leg
    q1 = dirichlet(6*g1)
    residual = sp.expand(-mode_change(g1, q1, w)/b)
    v = sp.S.Zero
    for j in range(sp.degree(residual, x), 0, -2):
        diag = n*(n + 7) - j*(j + 7)
        term = (residual.coeff(x, j)/diag)*x**j
        v += term
        residual = sp.expand(residual - A*term.diff(x, 2) + 8*x*term.diff(x) - n*(n + 7)*term)
    assert residual == 0
    acc = -(b*v.diff(x).subs(x, 0) + 3*q1.diff(x).subs(x, 0)*w.subs(x, 0))/10
    g2 = z + acc*x**2/2 + primitive(primitive(primitive(g1*w + m*v)))
    q2 = dirichlet(6*g2)
    projection = integral(A**3*w*(mode_change(g1, q1, v) + mode_change(g2, q2, w)))
    slope = sp.expand(projection.diff(z))
    central = -projection.subs(z, 0)/slope
    G = m + t*g1 + t**2*g2.subs(z, central)
    Q = b*A + t*q1 + t**2*q2.subs(z, central)
    K, g, P = axis_K(G, Q)
    assert K.coeff(t, 1) == 0
    quad = sp.Poly(K.coeff(t, 2), a, domain=sp.QQ)
    c2, c1, c0 = [quad.coeff_monomial(a**k) for k in (2, 1, 0)]
    # first-order axis data of the two tangent directions (u: g1 = x, eta: g1 = P_l)
    gx, Px = (sp.expand(g).coeff(t, 1), sp.expand(P).coeff(t, 1))
    dG_u, dG_eta = gx.coeff(a, 1), gx.coeff(a, 0)
    dP_u, dP_eta = Px.coeff(a, 1), Px.coeff(a, 0)
    return dict(c2=c2, c1=c1, c0=c0, dG=(dG_u, dG_eta), dP=(dP_u, dP_eta))


def tilt_axis(n):
    """Axis data of the affine tilt g1 = x (G = m + u x, Q = bA + u(x^3 - x))."""
    l, lam, b, m = seed_constants(n)
    u = sp.Symbol("u")
    K, g, P = axis_K(m + u*x, b*A + u*(x**3 - x))
    assert sp.expand(K).coeff(u, 1) == 0
    return sp.expand(g).coeff(u, 1), sp.expand(P).coeff(u, 1)


# ---------------------------------------------------------------- the Jacobi formula and its K-slope
mp.mp.dps = 40


def Khom(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def lower_root(K):
    lo, hi = mp.mpf(0), mp.mpf(1)/3
    for _ in range(200):
        mid = (lo + hi)/2
        if Khom(mid) < K:
            lo = mid
        else:
            hi = mid
    return (lo + hi)/2


def upper_root(K):
    lo, hi = mp.mpf(1)/3, mp.mpf(1)/2
    for _ in range(200):
        mid = (lo + hi)/2
        if Khom(mid) > K:
            lo = mid
        else:
            hi = mid
    return (lo + hi)/2


def xy(K):
    """(x, y) = (sqrt(b) W_xi(0), sqrt(10 m) W(0)); psi = arg(x + i y)."""
    m = lower_root(K)
    b = 1 - 3*m
    nu = (-7 + mp.sqrt(49 - 4*(mp.mpf(28)/3 - 10/(3*b))))/2
    z = mp.mpf(1)/2
    W = mp.hyp2f1(-nu, nu + 7, 4, z, zeroprec=4*mp.mp.prec, maxterms=10**6)
    Wxi = (-nu)*(nu + 7)/mp.mpf(8)*mp.hyp2f1(1 - nu, nu + 8, 5, z, zeroprec=4*mp.mp.prec, maxterms=10**6)
    return mp.sqrt(b)*Wxi, mp.sqrt(10*m)*W


def theta_c_slope(K):
    K = mp.mpf(K)
    h = mp.mpf(10)**-12
    x0, y0 = xy(K)
    xp, yp = xy(K + h)
    xm, ym = xy(K - h)
    dx, dy = (xp - xm)/(2*h), (yp - ym)/(2*h)
    return float(2/mp.pi*(x0*dy - y0*dx)/(x0**2 + y0**2))


def frame(Kf):
    mplus = float(upper_root(mp.mpf(Kf)))
    gam = math.sqrt(3*mplus - 1)
    return np.array([[0.0, gam**1.5], [gam**2, -2*gam**1.5]]), gam


def centre_slope(m):
    """dc/dK for c(K) = (log m_-, log 2 m_-(1 - m_-))."""
    dKdm = 8*(3*m**2*(1 - m)**2*(1 - 2*m) - 2*m**3*(1 - m)*(1 - 2*m) - 2*m**3*(1 - m)**2)
    return np.array([1/m, (1 - 2*m)/(m*(1 - m))])/dKdm


def read_rp(path):
    rows = {}
    for line in open(path):
        if line.startswith('#'):
            continue
        f = line.split()
        if len(f) >= 12 and f[11].startswith('K_'):
            n = int(f[11][2:])
            rows[n] = dict(K=float(f[0]), Tc=float(f[2]), g_across=float(f[4]), dip=float(f[6]), off=float(f[7]),
                           eig=(float(f[8]), float(f[9])))
    return rows


def main():
    rp = read_rp(sys.argv[1])
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 11
    print("# Centre data of the radial phase at the resonances K_n, predicted from the bifurcation sheet. FLOATING POINT")
    print("# (exact rational sheet data; mpmath Jacobi slope; double-precision linear algebra). rp = rp_centre_f0.50.txt.")
    print("# odd n : g_across predicted vs rp;  even n: eigenvalues of H predicted vs rp.  Scaled units (hand-over frame).")
    print("# Theta_c' = dTheta_c/dK at K_n (Jacobi formula).  M_n(A-plane quadratic model) = K_n + dip/Theta_c' with rp's dip.")
    out = []
    for n in range(0, nmax + 1):
        l, lam, b, m = seed_constants(n)
        Kn = float(Khom(m))
        J, gam = frame(Kn)
        Ji = np.linalg.inv(J)
        mf = float(m)
        P0 = 2*mf*(1 - mf)
        cK = centre_slope(mf)
        Tp = theta_c_slope(Kn)
        gt, Pt = tilt_axis(n)
        Yt = Ji @ np.array([float(gt)/mf, float(Pt)/P0])
        # d0 = K/(2 g p) - 2 (1 - g)(p - g); its A-gradient at c (rp_centre.py)
        gd = np.array([-Kn/(2*mf*P0) + 2*mf*(P0 + 1 - 2*mf), -Kn/(2*mf*P0) - 2*P0*(1 - mf)])
        nX = J.T @ gd
        nX /= np.linalg.norm(nX)
        r = rp.get(n)
        if n % 2:
            s = odd_sheet(n)
            Ke = float(s['Ke'])
            Ae = np.array([float(s['dG'])/mf, float(s['dP'])/P0])
            Ye = Ji @ (Ae - cK*Ke)
            assert abs(nX @ Yt) < 1e-10*np.linalg.norm(Yt), "tilt tangent along the affine locus"
            g_pred = -Tp*Ke/(nX @ Ye)
            line = (f"n={n:2d} odd  K_n={Kn:.12f} gam={gam:.5f} Theta_c'={Tp:.6e} z={float(s['z']):+.6e} "
                    f"K_eps={Ke:+.6e} |Y_eps.n|={abs(nX @ Ye):.6e}  g_across pred={g_pred:+.6e}")
            if r:
                line += f" rp={r['g_across']:+.6e} rel.diff={(g_pred - r['g_across'])/r['g_across']:+.1e}"
                line += f"  M_n(quad,A-plane)={r['K'] + r['dip']/Tp:.12f}"
            out.append(dict(n=n, Kn=Kn, gam=gam, Tp=Tp, Ke=Ke, gpred=g_pred, grp=r['g_across'] if r else None,
                            dip=r['dip'] if r else None, Ye=Ye, Yt=Yt))
        else:
            s = even_sheet(n)
            c2, c1, c0 = (float(s[k]) for k in ('c2', 'c1', 'c0'))
            Yu = Ji @ np.array([float(s['dG'][0])/mf, float(s['dP'][0])/P0])
            Yeta = Ji @ np.array([float(s['dG'][1])/mf, float(s['dP'][1])/P0])
            assert abs(nX @ Yu) < 1e-10*np.linalg.norm(Yu)
            M = np.column_stack([Yu, Yeta])
            D2K = np.array([[2*c2, c1], [c1, 2*c0]])
            Mi = np.linalg.inv(M)
            D2k = Mi.T @ D2K @ Mi
            H = -Tp*D2k
            ev = np.linalg.eigvalsh(H)
            line = (f"n={n:2d} even K_n={Kn:.12f} gam={gam:.5f} Theta_c'={Tp:.6e} quad(u,eta)=({c2:+.4e},{c1:+.4e},"
                    f"{c0:+.4e})  eig H pred=({ev[0]:.5e},{ev[1]:.5e})")
            if r:
                line += (f" rp=({r['eig'][0]:.5e},{r['eig'][1]:.5e}) rel.diff=({(ev[0] - r['eig'][0])/r['eig'][0]:+.1e},"
                         f"{(ev[1] - r['eig'][1])/r['eig'][1]:+.1e})")
            out.append(dict(n=n, Kn=Kn, gam=gam, Tp=Tp, H=H, ev=ev, rpev=r['eig'] if r else None, D2k=D2k, Yt=Yu, Yeta=Yeta, quad=(c2, c1, c0)))
        print(line, flush=True)
    np.save(sys.argv[3] if len(sys.argv) > 3 else 'tops_seed.npy', np.array(out, dtype=object), allow_pickle=True)


if __name__ == '__main__':
    main()
