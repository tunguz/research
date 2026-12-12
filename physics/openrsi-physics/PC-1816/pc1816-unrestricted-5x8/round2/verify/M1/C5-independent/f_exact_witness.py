#!/usr/bin/env python3
"""C5 check F: exact (rational) realizations falsifying the 4 control clauses that are genuinely unsound, and
exact checks of the facts used in the validity proofs of the other 3 controls.
Realizations: K = diag(1,2,4) (rational, positive definite); every setting a K-orthogonal basis of rational
vectors (normalising each vector by sqrt(v^T K v) gives a K-orthonormal basis and changes none of the facts,
which are all invariant under nonzero rescaling of each vector).  Facts: R(a,b,m): a^T K^m b = 0;
P(a,b,k): a x (K^k b) = 0; E(a): a x (K a) = 0.  All arithmetic in sympy Rationals (EXACT).
Writes f_exact_witness.json."""
import json
import os

import sympy as sp

OUT = os.path.dirname(os.path.abspath(__file__))
K = sp.diag(1, 2, 4)


def Kp(m):
    return K ** m


def kperp(u, v):
    """a vector K-orthogonal to u and v: K^-1 (u x v)."""
    return K.inv() * u.cross(v)


def Rf(a, b, m):
    return (a.T * Kp(m) * b)[0, 0] == 0


def Pf(a, b, k):
    return a.cross(Kp(k) * b) == sp.zeros(3, 1)


def Ef(a):
    return a.cross(K * a) == sp.zeros(3, 1)


def basis(u, v):
    w = kperp(u, v)
    B = [u, v, w]
    for i in range(3):
        for j in range(3):
            if i != j:
                assert (B[i].T * K * B[j])[0, 0] == 0
    return B


def V(*x):
    return sp.Matrix([sp.Rational(t) for t in x])


def main():
    out = {}
    # ---- mutate_trans: -P((0,2),(1,2),1) | -R((0,2),(1,1),3) | R((1,1),(1,2),3)
    X = V(1, 1, 1)
    Y1 = V(8, -9, 1)                    # orthogonal to X and K^3 X
    Y2 = K.inv() * X                    # (0,2) = K (1,2)
    S0 = basis(X, kperp(X, V(1, 0, 0)))  # setting 0 contains X as outcome 2 (any completion)
    S1 = basis(Y1, Y2)
    a02, a11, a12 = X, S1[0], S1[1]
    prem = [Pf(a02, a12, 1), Rf(a02, a11, 3)]
    concl = [Rf(a11, a12, 3)]
    out['mutate_trans'] = {'premises_hold': all(prem), 'conclusion_holds': any(concl),
                           'falsified_exactly': all(prem) and not any(concl)}
    # ---- mutate_pole: -R((0,0),(2,1),3) | -R((0,1),(2,1),2) | P((0,2),(2,1),1)   [P((0,2),(2,1),1): (0,2) = l K (2,1)]
    X0, X1 = V(1, 1, 1), V(2, -17, 8)
    S0 = basis(X0, X1)
    d = (Kp(3) * S0[0]).cross(Kp(2) * S0[1])
    S2 = basis(kperp(d, V(1, 0, 0)), d)
    d = S2[1]
    prem = [Rf(S0[0], d, 3), Rf(S0[1], d, 2)]
    concl = [Pf(S0[2], d, 1)]
    out['mutate_pole'] = {'premises_hold': all(prem), 'conclusion_holds': any(concl),
                          'falsified_exactly': all(prem) and not any(concl)}
    # ---- perp_without_independence: -H((0,1),0,(0,0),(1,0),-2) | -H((0,1),1,(0,0),(1,0),-2) | E((0,1))
    #      H(a,m,b,c,j) = R(a,b,m) & R(a,c,m+j); coincident rays (0,0) ~ (1,0) allowed (no distinct-ray assumption)
    b = V(1, 0, 0)
    a = V(0, 1, 1)
    S0 = basis(b, a)
    S1 = basis(V(1, 0, 0), V(0, 1, 0))
    a, b, c = S0[1], S0[0], S1[0]
    prem = [Rf(a, b, 0), Rf(a, c, -2), Rf(a, b, 1), Rf(a, c, -1)]
    concl = [Ef(a)]
    out['perp_without_independence'] = {'premises_hold': all(prem), 'conclusion_holds': any(concl),
                                        'falsified_exactly': all(prem) and not any(concl),
                                        'note': 'witness has (0,0) parallel to (1,0): allowed in the no-distinct-ray model checked with --no-distinct'}
    # ---- eigR_without_E: -R((0,0),(0,1),-3) | R((0,0),(0,1),-2)
    S0 = basis(V(1, 1, 1), V(2, -17, 8))
    prem = [Rf(S0[0], S0[1], -3)]
    concl = [Rf(S0[0], S0[1], -2)]
    out['eigR_without_E'] = {'premises_hold': all(prem), 'conclusion_holds': any(concl),
                             'falsified_exactly': all(prem) and not any(concl)}
    # ---- facts behind the validity proofs of the other three controls (exact identities, symbolic K):
    # (i) same-setting P is impossible: a = l K^k b with a^T K b = 0 would need b^T K^(k+1) b = 0, impossible for K > 0.
    # (ii) eigR with E on the third vector of the same setting: 2D restriction argument (see report).
    # numerical confirmations are in d_semantics.json; here only a symbolic check of (ii) on a family:
    t = sp.symbols('t', real=True)
    k1, k2, k3 = sp.Rational(1), sp.Rational(3), sp.Rational(7)
    Kd = sp.diag(k1, k2, k3)
    # X2 = e3 eigenvector; X0, X1 K-orthogonal in span(e1, e2): X0 = (cos-like rational param) generic
    X0 = sp.Matrix([1, t, 0])
    X1 = sp.Matrix([-k2 * t, k1, 0])            # X0^T K X1 = -k1 k2 t + k1 k2 t = 0
    f3 = sp.simplify((X0.T * Kd ** -3 * X1)[0, 0])
    f2 = sp.simplify((X0.T * Kd ** -2 * X1)[0, 0])
    sol3 = sp.solve(sp.Eq(f3, 0), t)
    out['eigR_wrongE_family_check'] = {'X0^T K^-3 X1': str(sp.factor(f3)), 'X0^T K^-2 X1': str(sp.factor(f2)),
                                       'roots_of_first': [str(s) for s in sol3],
                                       'second_at_those_roots': [str(sp.simplify(f2.subs(t, s))) for s in sol3]}
    json.dump(out, open(os.path.join(OUT, 'f_exact_witness.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
