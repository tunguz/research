#!/usr/bin/env python3
"""Are the 7 mutated clauses of track M1's negative controls really UNSOUND?  (claim C5)

Semantics (check_closure_cnf.py docstring): K Hermitian positive definite; each setting x is a
K-orthonormal basis X_{x,0..2}; R(a,b,m): a^* K^m b = 0; P(a,b,k): a = lam K^k b (lam != 0);
E(a): K a = mu a; I(b,c): b^* K^r c = 0 for some integer r; H(a,m,b,c,j): R(a,b,m) and R(a,c,m+j).
A clause is UNSOUND iff some realization makes every negative literal's fact true and every positive
literal's fact false.

Part A: exact rational counterexamples (K = diag(1,2,3), real K-orthogonal vectors; scaling to K-norm 1
        changes no fact) for the mutations that are unsound.
Part B: for the other mutations, a machine check that the mutated clause is RUP (implied by unit
        propagation) with respect to the closure clauses of the UNMUTATED P4B11_M1 CNF, i.e. it is a
        logical consequence of valid schema instances and hence itself valid (sound).
        The same RUP test is run on the unsound ones (it must fail there).
"""
import gzip
import json
import os
from fractions import Fraction as F

OUT = os.path.dirname(os.path.abspath(__file__))
SRCDIR = os.path.abspath(os.path.join(OUT, '..', '..', '..', 'steered', 'exact5x8'))
SRC = os.path.join(SRCDIR, 'proof', 'P4B11_M1')

K = [F(1), F(2), F(3)]           # diagonal


def Kp(v, n):
    return [K[i] ** n * v[i] for i in range(3)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def par(a, b):
    return all(x == 0 for x in cross(a, b)) and any(a) and any(b)


def R(a, b, m):
    return dot(a, Kp(b, m)) == 0


def P(a, b, k):
    return par(a, Kp(b, k))


def E(a):
    return par(Kp(a, 1), a)


def complete(u, v):
    """third vector K-orthogonal to u and v (real case): K w ~ u x v."""
    c = cross(u, v)
    return [c[i] / K[i] for i in range(3)]


def basis(u, v):
    w = complete(u, v)
    assert dot(u, Kp(v, 1)) == 0 and dot(u, Kp(w, 1)) == 0 and dot(v, Kp(w, 1)) == 0
    return [u, v, w]


def basis_from(u):
    """any K-orthogonal basis containing u (generic choice)."""
    t = [F(1), F(-1), F(2)]
    # v = t - (t^T K u / u^T K u) u  is K-orthogonal to u
    v = [t[i] - dot(t, Kp(u, 1)) / dot(u, Kp(u, 1)) * u[i] for i in range(3)]
    return basis(u, v)


def show(v):
    return [str(x) for x in v]


def partA():
    out = {}
    # 1. trans exponent shift:  -P((0,2),(1,2),1) | -R((0,2),(1,1),3) | R((1,1),(1,2),3)
    X1 = basis([F(1), F(1), F(1)], [F(57), F(-39), F(7)])          # X_10 := 3rd? order: (1,0),(1,1),(1,2)
    X1 = [X1[2], X1[0], X1[1]]                                       # (1,1) = (1,1,1), (1,2) = (57,-39,7)
    X0 = basis_from(Kp(X1[2], 1))                                    # (0,0) = K X_12 ...
    X0 = [X0[1], X0[2], X0[0]]                                       # ... placed at (0,2)
    prem = [P(X0[2], X1[2], 1), R(X0[2], X1[1], 3)]
    concl = [R(X1[1], X1[2], 3)]
    out['mutate_trans'] = {'clause': '-P((0,2),(1,2),1) | -R((0,2),(1,1),3) | +R((1,1),(1,2),3)',
                           'premises_true': prem, 'conclusions_true': concl,
                           'violated': all(prem) and not any(concl),
                           'witness': {'K': 'diag(1,2,3)', 'X0': [show(v) for v in X0], 'X1': [show(v) for v in X1]}}
    # 2. pole exponent shift:  -R((0,0),(2,1),3) | -R((0,1),(2,1),2) | P((0,2),(2,1),1)
    X0 = basis([F(1), F(1), F(1)], [F(3), F(-3), F(1)])
    d = cross(Kp(X0[0], 3), Kp(X0[1], 2))                            # X_00^T K^3 d = 0, X_01^T K^2 d = 0
    X2 = basis_from(d)
    X2 = [X2[1], X2[0], X2[2]]                                       # d placed at (2,1)
    prem = [R(X0[0], X2[1], 3), R(X0[1], X2[1], 2)]
    concl = [P(X0[2], X2[1], 1)]
    out['mutate_pole'] = {'clause': '-R((0,0),(2,1),3) | -R((0,1),(2,1),2) | +P((0,2),(2,1),1)',
                          'premises_true': prem, 'conclusions_true': concl,
                          'violated': all(prem) and not any(concl),
                          'witness': {'K': 'diag(1,2,3)', 'X0': [show(v) for v in X0], 'X2': [show(v) for v in X2]}}
    # 3. perp without its independence literal:
    #    -H((0,1),0,(0,0),(1,0),-2) | -H((0,1),1,(0,0),(1,0),-2) | E((0,1))
    #    witness with pairwise DISTINCT rays: X_00 = (1,1,1), X_01 = (1,-2,1), X_10 = K^2 X_00 = (1,4,9)
    X0 = basis([F(1), F(1), F(1)], [F(1), F(-2), F(1)])
    X1 = basis_from(Kp(X0[0], 2))
    a, b, c = X0[1], X0[0], X1[0]
    H1 = R(a, b, 0) and R(a, c, -2)
    H2 = R(a, b, 1) and R(a, c, -1)
    allv = X0 + X1
    distinct = all(not par(allv[i], allv[j]) for i in range(6) for j in range(i + 1, 6))
    out['perp_without_independence'] = {
        'clause': '-H((0,1),0,(0,0),(1,0),-2) | -H((0,1),1,(0,0),(1,0),-2) | +E((0,1))',
        'premises_true': [H1, H2], 'conclusions_true': [E(a)], 'violated': H1 and H2 and not E(a),
        'witness_rays_pairwise_distinct': distinct,
        'witness': {'K': 'diag(1,2,3)', 'X0': [show(v) for v in X0], 'X1': [show(v) for v in X1]}}
    # 4. eigR without E:  -R((0,0),(0,1),-3) | R((0,0),(0,1),-2)
    X0 = basis([F(1), F(1), F(1)], [F(13), F(-128), F(81)])
    prem = [R(X0[0], X0[1], -3)]
    concl = [R(X0[0], X0[1], -2)]
    out['eigR_without_E'] = {'clause': '-R((0,0),(0,1),-3) | +R((0,0),(0,1),-2)', 'premises_true': prem,
                             'conclusions_true': concl, 'violated': all(prem) and not any(concl),
                             'witness': {'K': 'diag(1,2,3)', 'X0': [show(v) for v in X0]}}
    return out


def partB():
    from pysat.solvers import Solver
    sections = json.load(open(SRC + '.sections.json'))
    vm = {int(k): v for k, v in json.load(gzip.open(SRC + '.varmap.json.gz', 'rt')).items()}
    inv = {json.dumps(o): i for i, o in vm.items()}
    clauses = []
    with gzip.open(SRC + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(x)
    closure = []
    pos = 0
    for s, n in sections:
        if s.startswith('closure:'):
            closure += clauses[pos:pos + n]
        pos += n

    def L(sign, obj):
        return inv[json.dumps(obj)] * sign
    muts = {
        'mutate_perp': [L(-1, ['H', [2, 1], 0, [0, 2], [3, 2], 2]), L(-1, ['H', [2, 2], -2, [0, 2], [3, 2], 2]),
                        L(-1, ['I', [0, 2], [3, 2]]), L(1, ['P', [2, 1], [2, 2], -1])],
        'mutate_chain': [L(-1, ['P', [0, 2], [1, 2], 1]), L(-1, ['P', [0, 1], [0, 2], -3]),
                         L(1, ['P', [0, 1], [1, 2], -3])],
        'mutate_eigR_wrong_eigenvector': [L(-1, ['E', [0, 2]]), L(-1, ['R', [0, 0], [0, 1], -3]),
                                          L(1, ['R', [0, 0], [0, 1], -2])],
        # the unsound ones (RUP must fail)
        'mutate_trans': [L(-1, ['P', [0, 2], [1, 2], 1]), L(-1, ['R', [0, 2], [1, 1], 3]), L(1, ['R', [1, 1], [1, 2], 3])],
        'mutate_pole': [L(-1, ['R', [0, 0], [2, 1], 3]), L(-1, ['R', [0, 1], [2, 1], 2]), L(1, ['P', [0, 2], [2, 1], 1])],
        'perp_without_independence': [L(-1, ['H', [0, 1], 0, [0, 0], [1, 0], -2]),
                                      L(-1, ['H', [0, 1], 1, [0, 0], [1, 0], -2]), L(1, ['E', [0, 1]])],
        'eigR_without_E': [L(-1, ['R', [0, 0], [0, 1], -3]), L(1, ['R', [0, 0], [0, 1], -2])],
    }
    out = {}
    with Solver(name='minisat22', bootstrap_with=closure) as s:
        for k, c in muts.items():
            st, prop = s.propagate(assumptions=[-l for l in c])
            out[k] = {'RUP_wrt_unmutated_closure_clauses': st is False, 'propagated': len(prop)}
    out['closure_clauses_used'] = len(closure)
    return out


def main():
    res = {'partA_exact_counterexamples': partA(), 'partB_rup_implied_by_valid_closure': partB(),
           'proofs_of_validity': {
               'mutate_perp': 'P((2,1),(2,2),k) is false in every realization for every k: (2,1),(2,2) are distinct '
                              'members of one K-orthonormal basis, and (2,1) = lam K^k (2,2) would give '
                              '(2,1)^*K(2,2) = conj(lam) (2,2)^*K^(k+1)(2,2) != 0.  The ORIGINAL clause (conclusion '
                              'P((2,1),(2,2),-2)) is a valid perp instance, so its premises H,H,I are jointly '
                              'unsatisfiable; hence the mutated clause (conclusion P(..,-1)) is valid too.',
               'mutate_chain': 'the premise P((0,1),(0,2),-3) is false in every realization (same-setting pair, as '
                               'above), so the clause is satisfied in every realization.',
               'mutate_eigR_wrong_eigenvector': 'if X_02 is an eigenvector of K then X_00, X_01 lie in the K-invariant '
                                                'plane X_02^perp; with K = diag(k1,k2) there and s_i = conj(alpha_i)beta_i, '
                                                'K-orthogonality gives k1 s1 + k2 s2 = 0, so X_00^*K^n X_01 = '
                                                'k1 s1 (k1^(n-1) - k2^(n-1)), which vanishes for one n != 1 iff it '
                                                'vanishes for all n != 1.  Equivalently: eigR + set give R(X_00,X_02,-3), '
                                                'pole gives E(X_00), eigR gives R(X_00,X_01,-2).'}}
    A = res['partA_exact_counterexamples']
    B = res['partB_rup_implied_by_valid_closure']
    res['summary'] = {
        'unsound_mutations_with_exact_counterexample': [k for k, v in A.items() if v['violated']],
        'mutations_that_are_valid_clauses(RUP from valid closure clauses)':
            [k for k in ('mutate_perp', 'mutate_chain', 'mutate_eigR_wrong_eigenvector')
             if B[k]['RUP_wrt_unmutated_closure_clauses']],
        'rup_fails_on_unsound_ones': all(not B[k]['RUP_wrt_unmutated_closure_clauses'] for k in A)}
    json.dump(res, open(os.path.join(OUT, 'semantic_mutants.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
