#!/usr/bin/env python3
"""Exact sanity check of the core-0 argument (steered-vector convention:
edge u-v  <=>  u^* v = 0 (Hermitian);  same setting  <=>  u^* K v = 0, K = G^{-1} > 0).

Symbolic part (sympy, exact): for a generic positive diagonal K and generic
complex C-vectors made K-orthogonal, the solution space of the core-0 edge
constraints forces A2 in span{K C1} and B1 in span{K^{-1} C1}, and then
A2^* B1 = conj(a) b C1^* C1 != 0, contradicting edge A2-B1.
Random exact instances with Gaussian-rational vectors and rational K."""
import json
import random

import sympy as sp

random.seed(20261207)


def H(u, v):            # u^* v
    return sp.expand((u.H * v)[0, 0])


def rand_vec():
    return sp.Matrix([sp.Rational(random.randint(-9, 9), random.randint(1, 5)) + sp.I * sp.Rational(random.randint(-9, 9), random.randint(1, 5)) for _ in range(3)])


def kgs(vs, K):         # exact K-Gram-Schmidt without normalisation
    out = []
    for v in vs:
        w = v
        for u in out:
            w = w - (H(u, K * w) / H(u, K * u)) * u
        out.append(sp.simplify(w))
    return out


results = []
for trial in range(5):
    K = sp.diag(*[sp.Rational(random.randint(1, 30), random.randint(1, 7)) for _ in range(3)])
    C0, C1, C2 = kgs([rand_vec(), rand_vec(), rand_vec()], K)
    assert H(C0, K * C1) == 0 and H(C0, K * C2) == 0 and H(C1, K * C2) == 0
    # A2: A2 ⊥ C0, A2 ⊥ C2  (edges A2-C0, A2-C2): A2 in nullspace of [C0^*; C2^*]
    NA = sp.Matrix.vstack(C0.H, C2.H).nullspace()
    assert len(NA) == 1
    a_par = sp.Matrix.hstack(NA[0], K * C1).rank(simplify=True) == 1
    # B: B0 ⊥ C1, B2 ⊥ C1 (edges B0-C1, B2-C1); B0,B1,B2 mutually K-orthogonal.
    # B0, B2 are independent vectors of C1^perp, hence span it; B1 is K-orthogonal to both:
    W = C1.H.nullspace()           # basis of C1^perp (standard)
    assert len(W) == 2
    NB = sp.Matrix.vstack(*[(w.H * K) for w in W]).nullspace()
    assert len(NB) == 1
    b_par = sp.Matrix.hstack(NB[0], K.inv() * C1).rank(simplify=True) == 1
    prod = sp.simplify(H(NA[0], NB[0]))
    results.append({'trial': trial, 'A2_parallel_KC1': bool(a_par), 'B1_parallel_KinvC1': bool(b_par), 'A2^*B1_nonzero': prod != 0,
                    'identity_(KC1)^*(K^-1 C1)==C1^*C1': sp.simplify(H(K * C1, K.inv() * C1) - H(C1, C1)) == 0})
    print(results[-1], flush=True)

# fully symbolic identity check with generic K and C1
k1, k2, k3 = sp.symbols('k1 k2 k3', positive=True)
x = sp.symbols('x1:4'); y = sp.symbols('y1:4', real=True)
K = sp.diag(k1, k2, k3)
C1 = sp.Matrix([x[i] + sp.I * y[i] for i in range(3)]).subs({x[i]: sp.Symbol(f'x{i+1}', real=True) for i in range(3)})
ident = sp.simplify((K * C1).H * (K.inv() * C1) - C1.H * C1)[0, 0] == 0
print('symbolic identity (K C1)^* (K^-1 C1) == C1^* C1 :', ident)
json.dump({'instances': results, 'symbolic_identity': bool(ident)}, open('core0_exact.json', 'w'), indent=1, default=str)
