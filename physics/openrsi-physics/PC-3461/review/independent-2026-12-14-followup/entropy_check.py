"""Independent check of the fixed-spin area comparison on the first (order-0) branch.

Claim under test (research/physics.md, eq. (2); manuscript eq. (8.4)):

    A_H / A_Kerr(J_-, J_+) - 1 = (3683/1805895000) tau^4 + O(tau^6),   tau = G'''(0)/G(0),

on the slice G'(0) = 0, where the Kerr comparator has the same two angular momenta.

What is independent here
  * the non-affine profiles come from the collocation solver in ../independent-2026-12-14;
  * area and both Komar integrals are obtained by direct quadrature of the densities
    (omega' = sqrt(K)/(G P^2) integrated numerically), not from the endpoint formulas;
  * the endpoint formulas D = 4(1-U)/sqrt(K) and int h(m_i) = l_i D (q_i + 2U) are then
    tested against that quadrature;
  * the coefficient is extracted by Richardson extrapolation in tau, not by a Taylor recurrence.
The Kerr closed forms were re-derived by hand from the same definitions and are self-tested
below by running an affine profile through the quadrature.

An extra diagnostic, not in the repository: for each new solution, the sign of
    sigma = E_0(t) - 10/(3b)
at its Kerr comparator (b = 1 - 3m, t = z/b). E_0(t) is the lowest eigenvalue of the
linearised operator H_t of the manuscript's eq. (4.2). sigma > 0 is the "small" side of the
resonance curve, where the resonant mode of the Kerr throat has a positive eigenvalue;
sigma < 0 is the "large" side.

Floating-point numerics at 60 digits; not a proof.
Run:  python3 entropy_check.py [N]        (N even, default 32; needs numpy and mpmath)
"""
import functools
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'independent-2026-12-14'))

import mpmath as mp  # noqa: E402
import numpy as np  # noqa: E402

from branch_check import Solver, mpinv  # noqa: E402

print = functools.partial(print, flush=True)
mp.mp.dps = 60
CLAIM = mp.mpf(3683)/1805895000


def newton(s, G, cons, maxit=30):
    """Gauss-Newton stopped on the step size (the residual has a discretisation floor)."""
    stop = mp.mpf(10)**(-mp.mp.dps + 14)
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


def integrator(s):
    """Matrix I with (I f)(x) = int_{-1}^x f, exact for polynomials of degree < N."""
    N = s.N
    A = s.D1.copy()
    A[N, :] = mp.mpf(0)
    A[N, N] = mp.mpf(1)
    Ainv = mpinv(A)
    Ainv[:, N] = mp.mpf(0)
    return Ainv


def charges(s, G, Int):
    """Dimensionless area a_H and spins j_-, j_+ by direct quadrature (L = 2, Lambda = -1)."""
    d = s.diagnostics(G)
    P, Q1, K = d['P'], d['Q1'], d['K'][s.mid]
    om = Int.dot(mp.sqrt(K)/(G*P**2))          # omega, normalised to vanish at x = -1
    D = om[0]
    qm, qp = abs(Q1[-1]), abs(Q1[0])
    lm = 2*G[-1]*mp.sqrt(P[-1])/qm              # primitive generators: v_- = lm e_2,
    lp = 2*G[0]*mp.sqrt(P[0])/qp                #                       v_+ = lp(-D e_1 + e_2)
    a = lm*lp*D/2                               # A_H = 8 pi^2 lm lp D, a_H = A_H/(2 pi^2 L^3)
    Im = lm*Int.dot(P*om/G)[0]                  # int h(v_-) dx
    Ip = lp*Int.dot(P*(D-om)/G)[0]              # int h(-v_+) dx
    U = Int.dot(G)[0]
    return dict(a=a, jm=a*Im/4, jp=a*Ip/4, D=D, U=U, K=K, lm=lm, lp=lp, qm=qm, qp=qp, Im=Im, Ip=Ip,
                maxE=max(abs(e) for e in d['E']), dK=max(abs(k-K) for k in d['K']))


def kerr(m, z):
    """Closed forms for G = m + z x, Q = (1-x^2)(1-3m-zx)."""
    a2 = 2*m*(m*m-z*z)*(1-2*m)/((1-3*m)**2-z*z)**2
    jm2 = a2*(m-z)*(1-2*m)*(1-m+z)/((m+z)*(1-3*m+z)**2)
    jp2 = a2*(m+z)*(1-2*m)*(1-m-z)/((m-z)*(1-3*m-z)**2)
    return mp.sqrt(a2), mp.sqrt(jm2), mp.sqrt(jp2)


def lowest_eigenvalue(s, t):
    """E_0(t) of H_t w = -B w'' - 4 B' w' - (14/3) B'' w, B = (1-x^2)(1-t x), regular ends."""
    x = s.x
    B = (1-x**2)*(1-t*x)
    B1 = -t - 2*x + 3*t*x**2
    B2 = -2 + 6*t*x
    L = -B[:, None]*s.D2 - 4*B1[:, None]*s.D1
    for i in range(s.N+1):
        L[i, i] = L[i, i] - mp.mpf(14)/3*B2[i]
    ev = mp.eig(mp.matrix(L.tolist()), left=False, right=False)
    real = sorted(mp.re(e) for e in ev if abs(mp.im(e)) < mp.mpf(10)**(-20))
    return real[0]


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 32
    s = Solver(N)
    x, mid = s.x, s.mid
    Int = integrator(s)
    m0 = mp.mpf(3)/14
    print(f'N = {N}, {mp.mp.dps} digits')

    # --- self-tests --------------------------------------------------------------------
    worst = mp.mpf(0)
    for (m, z) in [(m0, mp.mpf(0)), (mp.mpf('0.2'), mp.mpf('0.03')), (mp.mpf('0.25'), mp.mpf('-0.05'))]:
        c = charges(s, m + z*x, Int)
        ak, jm, jp = kerr(m, z)
        worst = max(worst, abs(c['a']/ak-1), abs(c['jm']/jm-1), abs(c['jp']/jp-1))
    print('self-test, quadrature vs Kerr closed forms (3 affine profiles): max relative error',
          mp.nstr(worst, 3))
    e0 = lowest_eigenvalue(s, mp.mpf(0))
    print('self-test, E_0(0) - 28/3 =', mp.nstr(e0 - mp.mpf(28)/3, 3))

    # --- the branch --------------------------------------------------------------------
    print()
    print('  tau      excess = a_H/a_K - 1      excess/tau^4            endpoint-formula errors'
          '      sigma/tau^2      max|E|')
    G = np.array([m0]*(N+1), dtype=object)
    rows = []
    first = True
    for ts in ['0.02', '0.04', '0.08', '0.16', '0.32', '0.64', '1', '2']:
        tau = mp.mpf(ts)

        def cons(G, tau=tau):
            r1 = s.D1[mid, :]
            r2 = s.D3[mid, :].copy()
            r2[mid] = r2[mid] - tau
            return np.array([r1.dot(G), r2.dot(G)], dtype=object), np.vstack([r1, r2])
        if first:
            G = G + tau*x**3/28
            first = False
        G = newton(s, G, cons)
        c = charges(s, G, Int)
        zg = (G[0]-G[-1])/2
        mg = c['U']/2
        sol = mp.findroot(lambda m, z: (kerr(m, z)[1]-c['jm'], kerr(m, z)[2]-c['jp']), (mg, zg))
        mk, zk = sol[0], sol[1]
        ak = kerr(mk, zk)[0]
        excess = c['a']/ak - 1
        errD = abs(c['D']*mp.sqrt(c['K'])/(4*(1-c['U'])) - 1)
        errm = abs(c['Im']/(c['lm']*c['D']*(c['qm']+2*c['U'])) - 1)
        errp = abs(c['Ip']/(c['lp']*c['D']*(c['qp']+2*c['U'])) - 1)
        bk = 1 - 3*mk
        sigma = lowest_eigenvalue(s, zk/bk) - 10/(3*bk)
        rows.append((tau, excess, sigma))
        print('  %-5s  %-24s  %-22s  %-9s %-9s %-9s  %-15s  %s' % (
            ts, mp.nstr(excess, 16), mp.nstr(excess/tau**4, 14), mp.nstr(errD, 2), mp.nstr(errm, 2),
            mp.nstr(errp, 2), mp.nstr(sigma/tau**2, 10), mp.nstr(c['maxE'], 2)))

    # --- Richardson extrapolation of excess/tau^4 = c4 + c6 tau^2 + c8 tau^4 + ... -------
    f = [r[1]/r[0]**4 for r in rows[:4]]                 # tau = 0.02, 0.04, 0.08, 0.16
    r1 = [(4*f[i]-f[i+1])/3 for i in range(3)]
    r2 = [(16*r1[i]-r1[i+1])/15 for i in range(2)]
    r3 = (64*r2[0]-r2[1])/63
    print()
    print('leading coefficient, extrapolated :', mp.nstr(r3, 18))
    print('repository value 3683/1805895000  :', mp.nstr(CLAIM, 18))
    print('relative difference               :', mp.nstr(r3/CLAIM-1, 3))
    g = [r[2]/r[0]**2 for r in rows[:3]]
    s1 = [(4*g[i]-g[i+1])/3 for i in range(2)]
    print('sigma/tau^2 as tau -> 0           :', mp.nstr((16*s1[0]-s1[1])/15, 12),
          ' (positive: comparator on the small side of the resonance curve)')


if __name__ == '__main__':
    main()
