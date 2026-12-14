"""Independent numerical check of the claimed non-affine solutions (Lambda = -1, c = 1).

Written from scratch on 2026-12-14 as a review of the PC-3461 folder. It shares no code
with the repository's contraction argument or interval shooting programs.

Method: Chebyshev collocation in 60-digit arithmetic on [-1, 1] of

    Q'' = -2 + 6 G,   Q(+-1) = 0,
    Q (G'''' - G''' G'/G) + 3 Q' G''' + 10 G G'' = 0,

the second line being (Q^3 G'''/G)' = -10 Q^2 G'' divided by Q^2/G. The collocated system
is solved by Gauss-Newton with side conditions that pick one member of the two-parameter
solution family. P, K and the constraint E are then formed from their definitions:
K must be constant and E must vanish for the full horizon equations to hold
(check_reduction.py proves that implication symbolically).

This is floating-point numerics, not a proof. Its role is to confirm by a different method
that the solutions exist, stay regular and are far from affine.

Run:  python3 branch_check.py [N]      (N even, default 32; needs numpy and mpmath)
"""
import functools
import sys

import mpmath as mp
import numpy as np

print = functools.partial(print, flush=True)
mp.mp.dps = 60


def cheb(N):
    """Chebyshev points x_j = cos(pi j / N) and the first differentiation matrix."""
    x = np.array([mp.cos(mp.pi*j/N) for j in range(N+1)], dtype=object)
    if N % 2 == 0:
        x[N//2] = mp.mpf(0)
    cc = [mp.mpf(2) if j in (0, N) else mp.mpf(1) for j in range(N+1)]
    D = np.empty((N+1, N+1), dtype=object)
    for i in range(N+1):
        for j in range(N+1):
            if i != j:
                D[i, j] = (cc[i]/cc[j])*(-1)**(i+j)/(x[i]-x[j])
    for i in range(N+1):
        D[i, i] = -sum(D[i, j] for j in range(N+1) if j != i)
    return x, D


def mpinv(A):
    return np.array(mp.inverse(mp.matrix(A.tolist())).tolist(), dtype=object)


class Solver:
    def __init__(self, N):
        assert N % 2 == 0, 'N must be even so that x = 0 is a grid point'
        self.N = N
        self.x, D = cheb(N)
        self.D1 = D
        self.D2 = D.dot(D)
        self.D3 = self.D2.dot(D)
        self.D4 = self.D3.dot(D)
        n = N+1
        # S solves Q'' = r with Q(+-1) = 0 by collocation at the interior points
        S = np.empty((n, n), dtype=object)
        S[:, :] = mp.mpf(0)
        S[1:N, 1:N] = mpinv(self.D2[1:N, 1:N])
        self.S = S
        self.Q0 = S.dot(np.array([mp.mpf(-2)]*n, dtype=object))
        self.S6 = 6*S
        self.D1S6 = self.D1.dot(self.S6)
        self.mid = N//2

    def fields(self, G):
        Q = self.Q0 + self.S6.dot(G)
        return dict(G=G, Q=Q, G1=self.D1.dot(G), G2=self.D2.dot(G), G3=self.D3.dot(G),
                    G4=self.D4.dot(G), Q1=self.D1.dot(Q))

    def F(self, G):
        f = self.fields(G)
        a = f['G4'] - f['G3']*f['G1']/G
        return f['Q']*a + 3*f['Q1']*f['G3'] + 10*G*f['G2'], f, a

    def J(self, G, f, a):
        """Jacobian of F with respect to the grid values of G."""
        def col(v):
            return v[:, None]
        M = (col(a)*self.S6
             + col(f['Q'])*(self.D4 - col(f['G1']/G)*self.D3 - col(f['G3']/G)*self.D1)
             + 3*col(f['G3'])*self.D1S6 + 3*col(f['Q1'])*self.D3 + 10*col(G)*self.D2)
        dvec = f['Q']*f['G3']*f['G1']/G**2 + 10*f['G2']
        for i in range(self.N+1):
            M[i, i] = M[i, i] + dvec[i]
        return M

    def solve(self, G, cons, tol=mp.mpf(10)**(-45), maxit=40):
        """Gauss-Newton. cons(G) returns (values, rows) of the linear side conditions.

        The collocated equations have a two-dimensional solution family, so the square
        system is rank-deficient; the side conditions are appended and the overdetermined
        system is solved through its normal equations.
        """
        nrm = None
        for _ in range(maxit):
            Fv, f, a = self.F(G)
            cv, cr = cons(G)
            res = np.concatenate([Fv, cv])
            A = np.vstack([self.J(G, f, a), cr])
            nrm = max(abs(r) for r in res)
            if nrm < tol:
                break
            At = A.T
            dG = mp.lu_solve(mp.matrix(At.dot(A).tolist()), mp.matrix(At.dot(-res).tolist()))
            G = G + np.array([dG[i] for i in range(self.N+1)], dtype=object)
        return G, nrm

    def diagnostics(self, G):
        f = self.fields(G)
        Q, G1, Q1 = f['Q'], f['G1'], f['Q1']
        u = G1/G
        P = G*self.D1.dot(Q*u) + 2*G*(1-G)
        v = self.D1.dot(P)/P
        K = G*P**2*self.D1.dot(Q*v) - 2*G**2*P**2 + P**3
        Kmid = K[self.mid]
        H1 = P/G - 2 + 2*G
        H2 = Kmid/(G*P**2) - P/G + 2*G
        E = Q1*(2*u+v) - Q*(u**2+u*v+v**2) - 2*H1 - H2
        return dict(f, P=P, K=K, E=E, u=u, v=v)


def report(s, G, label):
    d = s.diagnostics(G)
    K = d['K']

    def ns(z):
        return mp.nstr(z, 12)
    print(f'--- {label}')
    print('  G range       :', ns(min(G)), ns(max(G)), '   G(-1),G(1):', ns(G[-1]), ns(G[0]))
    print("  G''' range    :", ns(min(d['G3'])), ns(max(d['G3'])))
    print('  P range       :', ns(min(d['P'])), ns(max(d['P'])))
    print('  Q interior min:', ns(min(d['Q'][1:-1])),
          "  Q'(-1), Q'(1):", ns(d['Q1'][-1]), ns(d['Q1'][0]))
    print('  K (mid)       :', mp.nstr(K[s.mid], 25),
          '  max|K-Kmid| =', mp.nstr(max(abs(k-K[s.mid]) for k in K), 5))
    print('  max|E|        :', mp.nstr(max(abs(e) for e in d['E']), 5))
    g3 = d['G3']
    sc = sum(1 for i in range(len(g3)-1) if g3[i]*g3[i+1] < 0)
    print("  sign changes of G''' on grid:", sc)
    return d


def even_constraints(s, delta):
    """Side conditions for the reflection-symmetric family: G even, G''''(0) = delta G(0)."""
    N, mid = s.N, s.mid
    one = mp.mpf(1)

    def cons(G):
        rows, vals = [], []
        for j in range(mid):
            r = np.array([mp.mpf(0)]*(N+1), dtype=object)
            r[j] = one
            r[N-j] = -one
            rows.append(r)
            vals.append(G[j]-G[N-j])
        r2 = s.D4[mid, :].copy()
        r2[mid] = r2[mid] - delta
        rows.append(r2)
        vals.append(r2.dot(G))
        return np.array(vals, dtype=object), np.vstack(rows)
    return cons


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 32
    s = Solver(N)
    x, mid = s.x, s.mid

    print(f'N = {N}, {mp.mp.dps} digits')
    print("=== order 0 branch: G'(0) = 0, G'''(0) = eps * G(0) ===")
    m0 = mp.mpf(3)/14
    print('  K_0 =', mp.nstr(8*m0**3*(1-m0)**2*(1-2*m0), 25), ' at the homogeneous seed G = 3/14')
    G = np.array([m0]*(N+1), dtype=object)
    for eps in ['0.0001', '0.01', '0.1', '0.3', '0.6', '1.0', '1.5', '2.0']:
        e = mp.mpf(eps)

        def cons(G, e=e):
            r1 = s.D1[mid, :]
            r2 = s.D3[mid, :].copy()
            r2[mid] = r2[mid] - e
            return np.array([r1.dot(G), r2.dot(G)], dtype=object), np.vstack([r1, r2])
        if eps == '0.0001':
            G = G + e*x**3/28
        G, nrm = s.solve(G, cons)
        report(s, G, f'eps={eps}  (Newton residual {mp.nstr(nrm, 3)})')

    print()
    print("=== order 1 even branch: G even, G''''(0) = delta * G(0) ===")
    m1 = mp.mpf(7)/26
    K1 = 8*m1**3*(1-m1)**2*(1-2*m1)
    print('  K_1 =', mp.nstr(K1, 25), ' at the homogeneous seed G = 7/26')
    for side in (['-0.02', '-0.1', '-0.3', '-0.6'], ['0.02', '0.1', '0.3', '0.6']):
        Gprev = None
        for dl in side:
            delta = mp.mpf(dl)
            G0 = np.array([m1]*(N+1), dtype=object) + delta*m1*x**4/24 if Gprev is None else Gprev
            Gprev, nrm = s.solve(G0, even_constraints(s, delta))
            Kv = s.diagnostics(Gprev)['K'][mid]
            print('  delta=%6s  K=%s  K/K_1-1=%s  G(0)=%s  Newton residual %s' % (
                dl, mp.nstr(Kv, 22), mp.nstr(Kv/K1-1, 8), mp.nstr(Gprev[mid], 12), mp.nstr(nrm, 3)))
    print('  (K exceeds K_1 on the delta > 0 side; order1_max.py locates the maximum.)')


if __name__ == '__main__':
    main()
