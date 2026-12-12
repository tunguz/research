#!/usr/bin/env python3
"""Exact check that the A2~C0 ray coincidence (and the extra A0-B2 orthogonality) in the
track's core-12 realization is an artifact of choosing A0 = K-Gram-Schmidt(e3): with a
generic seed vector for A0 all nine rays are pairwise non-parallel across settings and all
core edges / K-orthonormality relations still hold exactly (sympy, Q(sqrt3))."""
import json, os
import sympy as sp
OUT = os.path.dirname(os.path.abspath(__file__))
CORE = [((0, 1), (1, 1)), ((0, 1), (1, 2)), ((0, 1), (2, 2)), ((1, 0), (2, 1)), ((1, 2), (2, 1)), ((1, 2), (2, 2))]
names = {0: 'A', 1: 'B', 2: 'C'}
z = lambda e: sp.nsimplify(sp.radsimp(sp.simplify(e))) == 0
if __name__ == '__main__':
    r3 = sp.sqrt(3)
    K = sp.Matrix([[1, sp.Rational(2, 3), r3 / 2], [sp.Rational(2, 3), 1, r3 / 2], [r3 / 2, r3 / 2, 1]])
    Ki = sp.simplify(K.inv())
    E = sp.eye(3)
    ip = lambda a, b: sp.simplify((a.T * b)[0, 0])
    kp = lambda a, b: sp.simplify((a.T * K * b)[0, 0])
    cross = lambda a, b: sp.Matrix(a).cross(sp.Matrix(b))
    B2 = E[:, 0]; B1 = Ki * E[:, 1]
    x, y = sp.symbols('x y')
    cand = x * (Ki * B2) + y * (K * B1)
    Mx = sp.Matrix([[sp.diff(eq, x), sp.diff(eq, y)] for eq in [kp(B1, cand), kp(B2, cand)]])
    ns = Mx.nullspace(); assert len(ns) == 1
    B0 = sp.simplify(ns[0][0] * (Ki * B2) + ns[0][1] * (K * B1))
    C0 = Ki * B2; C1 = K * B1; C2 = Ki * cross(C0, C1); A1 = K * B0
    results = {}
    for tag, seed in [('track_choice_e3', E[:, 2]), ('generic_seed_(1,-2,3)', sp.Matrix([1, -2, 3]))]:
        A0 = sp.simplify(seed - A1 * (kp(A1, seed) / kp(A1, A1)))
        A2 = Ki * cross(A0, A1)
        S = {0: [A0, A1, A2], 1: [B0, B1, B2], 2: [C0, C1, C2]}
        ok = all(kp(S[a][i], S[a][i]).is_positive for a in S for i in range(3))
        ok &= all(z(kp(S[a][i], S[a][j])) for a in S for i in range(3) for j in range(i + 1, 3))
        ok &= all(z(ip(S[a][i], S[b][j])) for (a, i), (b, j) in CORE)
        par, extra = [], []
        for a in S:
            for b in S:
                if b <= a:
                    continue
                for i in range(3):
                    for j in range(3):
                        lab = '%s%d~%s%d' % (names[a], i, names[b], j)
                        if all(z(c) for c in cross(S[a][i], S[b][j])):
                            par.append(lab)
                        if ((a, i), (b, j)) not in CORE and z(ip(S[a][i], S[b][j])):
                            extra.append(lab.replace('~', '-'))
        dmin = min(1 - float(sp.N(ip(S[a][i], S[b][j]) ** 2 / (ip(S[a][i], S[a][i]) * ip(S[b][j], S[b][j])), 30))
                   for a in S for b in S if b > a for i in range(3) for j in range(3))
        results[tag] = {'all_core_relations_exact': bool(ok), 'coincident_rays': par,
                        'extra_orthogonal_pairs': extra, 'least_ray_distance': dmin}
    print(json.dumps(results, indent=1))
    json.dump(results, open(os.path.join(OUT, 'generic_A0_core12.json'), 'w'), indent=1)
