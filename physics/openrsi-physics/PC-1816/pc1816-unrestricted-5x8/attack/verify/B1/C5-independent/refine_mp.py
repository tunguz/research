#!/usr/bin/env python3
"""High-precision (mpmath, 60 digits) minimum-norm Newton refinement of a double-precision
realization of a subgraph, in the raw formulation:
  unknowns K = diag(1, k1, k2) and vectors v_{x,i} in C^3 (real/imag parts);
  equations v_{x,i}^* K v_{x,j} = delta_ij (i <= j) and u^* w = 0 for each edge.
Quadratic decrease of the residual to ~1e-50 with a full-row-rank Jacobian is strong numerical
evidence of an exact solution nearby (Newton-Kantorovich heuristics).  Numerical, not exact.
usage: refine_mp.py TAG CORE DROP
"""
import json
import sys

import mpmath as mp
import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C5-independent')
import semantic_test as ST  # noqa: E402

mp.mp.dps = 60
B = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/'


def main():
    tag, k, drop = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    src = B + ('nonmax/results/cegar_P4B11_state.json' if tag == 'P4' else 'attack/exact/certify/exact_cegar_X4_state.json')
    core = [tuple(map(tuple, e)) for e in json.load(open(src))['cores'][k]]
    sub = core[:drop] + core[drop + 1:]
    P = 4
    res2, K, vec, cond = ST.realize(P, sub, 4242 + drop)
    k1, k2 = K[1, 1] / K[0, 0], K[2, 2] / K[0, 0]
    verts = [(x, i) for x in range(P) for i in range(3)]
    z = [mp.mpf(k1), mp.mpf(k2)]
    for v in verts:
        vv = vec[v] * np.sqrt(K[0, 0])  # rescale so K -> K/K00 keeps v^* K v = 1
        for c in vv:
            z += [mp.mpf(c.real), mp.mpf(c.imag)]
    n = len(z)

    def unpack(z):
        Kd = [mp.mpf(1), z[0], z[1]]
        V = {}
        for t, v in enumerate(verts):
            b = 2 + 6 * t
            V[v] = [mp.mpc(z[b + 2 * c], z[b + 2 * c + 1]) for c in range(3)]
        return Kd, V

    def F(z):
        Kd, V = unpack(z)
        out = []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    a, b = V[(x, i)], V[(x, j)]
                    s = sum(mp.conj(a[c]) * Kd[c] * b[c] for c in range(3))
                    if i == j:
                        out.append(mp.re(s) - 1)
                    else:
                        out += [mp.re(s), mp.im(s)]
        for (u, w) in sub:
            a, b = V[u], V[w]
            s = sum(mp.conj(a[c]) * b[c] for c in range(3))
            out += [mp.re(s), mp.im(s)]
        return out

    hist = []
    for it in range(6):
        f = F(z)
        nrm = mp.sqrt(sum(x * x for x in f))
        hist.append(float(mp.log10(nrm)) if nrm > 0 else -999)
        if nrm < mp.mpf(10) ** -50:
            break
        h = mp.mpf(10) ** -28
        J = mp.matrix(len(f), n)
        for c in range(n):
            zz = list(z)
            zz[c] += h
            fc = F(zz)
            for r in range(len(f)):
                J[r, c] = (fc[r] - f[r]) / h
        JJt = J * J.T
        y = mp.lu_solve(JJt, mp.matrix(f))
        dz = J.T * y
        z = [z[c] - dz[c] for c in range(n)]
    # smallest singular value of J (double precision is enough for the diagnostic)
    Jn = np.array([[float(J[r, c]) for c in range(n)] for r in range(J.rows)])
    sv = np.linalg.svd(Jn, compute_uv=False)
    Kd, V = unpack(z)
    rec = {'tag': tag, 'core': k, 'dropped_edge': drop, 'double_residual2': res2, 'condD_double': cond,
           'log10_residual_norm_by_iteration': hist, 'k1': float(Kd[1]), 'k2': float(Kd[2]),
           'condK': float(max(Kd) / min(Kd)), 'jac_shape': [J.rows, n], 'jac_sigma_min': float(sv[-1])}
    print(json.dumps(rec))


if __name__ == '__main__':
    main()
