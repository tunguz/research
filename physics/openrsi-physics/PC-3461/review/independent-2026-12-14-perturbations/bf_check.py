"""Independent check of the claimed violations of the effective AdS2 bound on two non-Kerr horizons.

Claim (research/spectrum/README.md): on the even order-one solutions with G''''(0)/G(0) = -6 and +4
the Durkee-Reall operator (arXiv:1012.4805, (2.20)) has an eigenvalue below -1/4 in the sectors
(0,0) and (2,-2) respectively, while the extremal Kerr-AdS throat with the same spins does not.

What is independent here
  * the operator: derived by SymPy from the coordinate metric in dr_operator.py, straight from the
    paper's formula (no frame connection typed by hand, nothing imported from research/spectrum);
  * the backgrounds: my own collocation solver (review/independent-2026-12-14/branch_check.py);
  * the discretisation: Rayleigh-Ritz with axis weights times Legendre polynomials, Gauss quadrature.

Validation: on homogeneous (Kerr) sections the torus-invariant spectrum must contain the
eigenvalues of Durkee and Reall's closed-form matrix (B.58) (re-typed from the paper in
../independent-2026-12-14-followup/spectrum_crosscheck.py) divided by 4 + 12 X.

Run:  python3 bf_check.py [N background] [digits]     (needs numpy, scipy, mpmath, sympy)
"""
import functools
import pathlib
import sys

import mpmath as mp
import numpy as np
import scipy.linalg as la
from numpy.polynomial import legendre as L

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'independent-2026-12-14'))
from branch_check import Solver, even_constraints, mpinv  # noqa: E402

import dr_operator  # noqa: E402

print = functools.partial(print, flush=True)
HEL = dr_operator.HEL


# ------------------------------------------------------------------ backgrounds
def integrator(s):
    N = s.N
    A = s.D1.copy()
    A[N, :] = mp.mpf(0)
    A[N, N] = mp.mpf(1)
    Ainv = mpinv(A)
    Ainv[:, N] = mp.mpf(0)
    return Ainv


def newton(s, G, cons, maxit=40):
    stop = mp.mpf(10)**(-mp.mp.dps + 12)
    for _ in range(maxit):
        Fv, f, a = s.F(G)
        cv, cr = cons(G)
        res = np.concatenate([Fv, cv])
        A = np.vstack([s.J(G, f, a), cr])
        At = A.T
        dG = mp.lu_solve(mp.matrix(At.dot(A).tolist()), mp.matrix(At.dot(-res).tolist()))
        step = np.array([dG[i] for i in range(s.N+1)], dtype=object)
        G = G + step
        if max(abs(v) for v in step) < stop:
            break
    return G


def interp(s, f, t):
    """Barycentric interpolation of grid values f at the points t (mpmath, then float)."""
    N = s.N
    wts = [(-1)**j*(mp.mpf(1)/2 if j in (0, N) else mp.mpf(1)) for j in range(N+1)]
    out = []
    for tt in t:
        tt = mp.mpf(float(tt))
        num = den = mp.mpf(0)
        for j in range(N+1):
            c = wts[j]/(tt - s.x[j])
            num += c*f[j]
            den += c
        out.append(float(num/den))
    return np.array(out)


def order_one(s, tau, G=None):
    """Even order-one solution with G''''(0) = tau G(0), by continuation from the seed 7/26."""
    m1 = mp.mpf(7)/26
    if G is None:
        G = np.array([m1]*(s.N+1), dtype=object)
        first = mp.mpf(tau)/abs(tau)/2
        G = G + first*m1*s.x**4/24
        path = [first]
        while abs(path[-1]) < abs(tau) - mp.mpf('0.75'):
            path.append(path[-1] + mp.mpf(tau)/abs(tau)*mp.mpf('0.75'))
        path.append(mp.mpf(tau))
    else:
        path = [mp.mpf(tau)]
    for d in path:
        G = newton(s, G, even_constraints(s, d))
    return G


def grid_data(s, G, t):
    """Background functions at the quadrature nodes t, with axis data. Uses Lambda = -1, c = 1."""
    d = s.diagnostics(G)
    Int = integrator(s)
    K = d['K'][s.mid]
    P, Q, Q1 = d['P'], d['Q'], d['Q1']
    P1, P2 = s.D1.dot(P), s.D2.dot(P)
    om = Int.dot(mp.sqrt(K)/(G*P**2))
    g = {n: interp(s, v, t) for n, v in dict(G=G, G1=d['G1'], G2=d['G2'], Q=Q, Q1=Q1, P=P, P1=P1, P2=P2, w=om).items()}
    Kf = float(K)
    lm = float(2*G[-1]*mp.sqrt(P[-1])/abs(Q1[-1]))
    lp = float(2*G[0]*mp.sqrt(P[0])/abs(Q1[0]))
    D = float(om[0])
    # area and spins from quadrature, as in the follow-up review (L = 2)
    Im = lm*float(Int.dot(P*om/G)[0])
    Ip = lp*float(Int.dot(P*(om[0]-om)/G)[0])
    a = lm*lp*D/2
    info = dict(K=Kf, lm=lm, lp=lp, D=D, area=a, jm=a*Im/4, jp=a*Ip/4,
                maxE=float(max(abs(e) for e in d['E'])), dK=float(max(abs(k-K) for k in d['K'])),
                Gmin=float(min(G)), Gmax=float(max(G)))
    return assemble_bg(g, Kf), info


def assemble_bg(g, K):
    G, G1, G2, Q, Q1, P, P1, P2, w = (g[n] for n in ('G', 'G1', 'G2', 'Q', 'Q1', 'P', 'P1', 'P2', 'w'))
    Q2 = -2 + 6*G
    A0 = Q/G
    A1 = (Q1*G - Q*G1)/G**2
    A2 = Q2/G - 2*Q1*G1/G**2 - Q*G2/G**2 + 2*Q*G1**2/G**3
    w1 = np.sqrt(K)/(G*P**2)
    w2 = w1*(-G1/G - 2*P1/P)
    return (A0, A1, A2, P, P1, P2, w, w1, w2, G, G1)


def seed_bg(m, t):
    """Homogeneous section G = m: equal-spin extremal Kerr-AdS (Lambda = -1, c = 1)."""
    one = np.ones_like(t)
    P = 2*m*(1-m)
    K = 8*m**3*(1-m)**2*(1-2*m)
    g = dict(G=m*one, G1=0*one, G2=0*one, Q=(1-3*m)*(1-t**2), Q1=-2*(1-3*m)*t, P=P*one, P1=0*one, P2=0*one)
    w1 = np.sqrt(K)/(m*P**2)
    g['w'] = w1*(t+1)
    ell = 2*m*np.sqrt(P)/(2*(1-3*m))
    D = 2*w1
    a = ell*ell*D/2
    j = a*ell*D*(2*(1-3*m) + 4*m)/4                # j = a l D (q + 2U)/4 with q = |Q'(1)|, U = 2m
    return assemble_bg(g, K), dict(K=K, lm=ell, lp=ell, D=D, area=a, jm=j, jp=j)


# ------------------------------------------------------------------ Rayleigh-Ritz
class Sector:
    def __init__(self, fn, nq=200):
        self.fn = fn
        self.t, self.wq = L.leggauss(nq)

    def matrices(self, bg, info, a, b, deg, sk=1.0):
        """Sector (a, b): winding a about the axis x = -1 and b about x = +1 (the document's convention)."""
        t, wq = self.t, self.wq
        p2 = a/info['lm']
        p1 = (a/info['lm'] + b/info['lp'])/info['D']
        aL, aR = a, -b
        args = tuple(bg) + (p1*np.ones_like(t), p2*np.ones_like(t), sk*np.ones_like(t))
        blk = {}
        for key, f in self.fn.items():
            M = np.empty((5, 5, len(t)), dtype=complex)
            raw = f(*args)
            for i in range(5):
                for j in range(5):
                    M[i, j, :] = raw[5*i + j]*np.ones_like(t)
            blk[key] = M
        G = bg[9]
        V = L.legvander(t, deg)                           # (nq, deg+1)
        dV = np.stack([L.legval(t, L.legder(np.eye(deg+1)[k])) for k in range(deg+1)], axis=1)
        phi, dphi = [], []
        for h in HEL:
            eL, eR = abs(aL - h)/2, abs(aR + h)/2
            wt = (1+t)**eL*(1-t)**eR
            dwt = wt*(eL/(1+t) - eR/(1-t))
            phi.append(wt[:, None]*V)
            dphi.append(dwt[:, None]*V + wt[:, None]*dV)
        n = deg+1
        Nm = np.zeros((5*n, 5*n), dtype=complex)
        Mm = np.zeros((5*n, 5*n))
        for i in range(5):
            Mm[i*n:(i+1)*n, i*n:(i+1)*n] = (phi[i]*(wq*G**2)[:, None]).T.dot(phi[i])
            for j in range(5):
                blkN = (dphi[i]*(wq*blk[(1, 1)][i, j])[:, None]).T.dot(dphi[j])
                blkN = blkN + (dphi[i]*(wq*blk[(1, 0)][i, j])[:, None]).T.dot(phi[j])
                blkN = blkN + (phi[i]*(wq*blk[(0, 1)][i, j])[:, None]).T.dot(dphi[j])
                blkN = blkN + (phi[i]*(wq*blk[(0, 0)][i, j])[:, None]).T.dot(phi[j])
                Nm[i*n:(i+1)*n, j*n:(j+1)*n] = blkN
        return Nm, Mm, (p1, p2)

    def spectrum(self, bg, info, a, b, deg, k=6, sk=1.0):
        Nm, Mm, p = self.matrices(bg, info, a, b, deg, sk)
        herm = np.abs(Nm - Nm.conj().T).max()
        ev = la.eigh((Nm + Nm.conj().T)/2, Mm, eigvals_only=True)
        return ev[:k], herm, p


# ------------------------------------------------------------------ Durkee-Reall (B.58), N = 1, zero fibre charge
def dr_block(kappa, X):
    S = 4.0*kappa*(kappa+1)
    lam = -4*X
    scale = 4 + 12*X
    bb = 2*(1+X)
    e = (lam + scale)/2
    d = e + bb
    z = zb = np.sqrt(d)
    u = np.sqrt(S)
    Dd = S - 8
    A = 2*lam + 12*bb + 4*e
    C = lam + 2*e + 10*bb
    M = Dd*np.eye(5) + np.array([
        [A,       2*zb*u, 2*z*u,  0,       0],
        [3*z*u,   C,      0,      Dd*zb/u, 0],
        [3*zb*u,  0,      C,      0,       Dd*z/u],
        [0,       4*z*u,  0,      0,       0],
        [0,       0,      4*zb*u, 0,       0]])
    return np.sort(np.linalg.eigvals(M).real)/scale


def kerr_same_spin(j):
    """m of the homogeneous section with dimensionless spin j (monotone on 0 < m < 1/3)."""
    def J(m):
        P = 2*m*(1-m)
        K = 8*m**3*(1-m)**2*(1-2*m)
        w1 = np.sqrt(K)/(m*P**2)
        ell = 2*m*np.sqrt(P)/(2*(1-3*m))
        D = 2*w1
        a = ell*ell*D/2
        return a*ell*D*(2*(1-3*m) + 4*m)/4
    lo, hi = 0.2, 0.3333
    for _ in range(200):
        mid = (lo+hi)/2
        if J(mid) < j:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    print('building the operator from the coordinate metric ...')
    fn, _ = dr_operator.coefficient_matrices()
    sec = Sector(fn, nq=200)
    t = sec.t

    print('\n=== 1. validation on homogeneous sections against Durkee-Reall (B.58) ===')
    for m in (7/26, 0.26802678662712):
        X = m/(1-3*m)
        bg, info = seed_bg(m, t)
        ev, herm, _ = sec.spectrum(bg, info, 0, 0, 20, k=40)
        ref = np.sort(np.concatenate([dr_block(kp, X) for kp in range(2, 9)]))
        worst = max(np.abs(ev - r).min() for r in ref[:20])
        print('m = %.14f  X = %.10f  Hermitian defect %.1e' % (m, X, herm))
        print('   lowest invariant eigenvalues (this code):', np.array2string(ev[:8], precision=10))
        print('   lowest (B.58)/(4+12X), kappa = 2..8     :', np.array2string(ref[:6], precision=10))
        print('   largest distance from the 20 lowest (B.58) values to my spectrum: %.2e' % worst)
        ev2, herm2, _ = sec.spectrum(bg, info, 2, -2, 20, k=6)
        print('   sector (2,-2): lowest', np.array2string(ev2[:4], precision=10), ' Hermitian defect %.1e' % herm2)
        ev3, _, _ = sec.spectrum(bg, info, 1, -1, 20, k=6)
        print('   sector (1,-1): lowest', np.array2string(ev3[:4], precision=10))

    s = Solver(N)
    print('\n=== 2. the two order-one horizons (N = %d, %d digits for the background) ===' % (N, mp.mp.dps))
    for tau, sector in ((-6, (0, 0)), (4, (2, -2))):
        G = order_one(s, tau)
        bg, info = grid_data(s, G, t)
        print('\ntau = %+d: K = %.13f  max|E| = %.1e  var K = %.1e  G in [%.6f, %.6f]'
              % (tau, info['K'], info['maxE'], info['dK'], info['Gmin'], info['Gmax']))
        print('   area %.11f  spins %.11f %.11f' % (info['area'], info['jm'], info['jp']))
        for sect in ((0, 0), (2, -2), (1, -1)):
            rows = []
            for deg in (12, 18, 24):
                ev, herm, p = sec.spectrum(bg, info, sect[0], sect[1], deg, k=4)
                rows.append((deg, ev[0], herm))
            flag = '   <-- claimed sector' if sect == sector else ''
            print('   sector %-7s lowest eigenvalue by degree: ' % (sect,)
                  + ', '.join('%d: %.12f' % (dg, e) for dg, e, _ in rows)
                  + '   (Hermitian defect %.1e)%s' % (rows[-1][2], flag))
        # quadrature independence
        sec2 = Sector(fn, nq=320)
        bg2, info2 = grid_data(s, G, sec2.t)
        ev, _, _ = sec2.spectrum(bg2, info2, sector[0], sector[1], 24, k=2)
        print('   claimed sector with 320 quadrature nodes: %.12f' % ev[0])
        # Kerr with the same spins
        mk = kerr_same_spin(info['jm'])
        Xk = mk/(1-3*mk)
        bgk, infok = seed_bg(mk, t)
        evk, _, _ = sec.spectrum(bgk, infok, sector[0], sector[1], 24, k=2)
        print('   Kerr with the same spin: m = %.14f, X = %.8f, area ratio - 1 = %.4e'
              % (mk, Xk, info['area']/infok['area'] - 1))
        print('   Kerr lowest eigenvalue in the same sector: %.12f   (B.58 kappa=2: %.12f)'
              % (evk[0], dr_block(2, Xk)[0]))


if __name__ == '__main__':
    main()
