#!/usr/bin/env python3
"""Independent re-computation of the Gell-Mann support functions of W (the box
that track N's robust bounds use as outer approximation) for chosen
configurations, with an independent formulation: CVXPY, Hermitian PSD 2x2
variables, plane bases from my own null-space computation, rays rebuilt from
search/library_sweep.  Compares with classify.jsonl supports.
Also samples random directions to report W's extent.  NUMERICAL.
Usage: support_check.py lib i,j,..  [lib i,j,.. ...]  -> support_check.jsonl"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
ANY = os.path.join(ROOT, 'round2/anystate')
sys.path.insert(0, os.path.join(ROOT, 'search'))
import itertools  # noqa: E402
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402
import library_sweep as LS  # noqa: E402


def gm():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def perp_basis(a):
    a = np.asarray(a, complex)
    a = a / np.linalg.norm(a)
    # Gram-Schmidt on standard vectors against a (rows: vectors u with <a,u> = 0, i.e. a^dag u = 0)
    out = []
    for e in np.eye(3, dtype=complex):
        u = e - a * np.vdot(a, e)
        for b in out:
            u = u - b * np.vdot(b, u)
        if np.linalg.norm(u) > 1e-6:
            out.append(u / np.linalg.norm(u))
        if len(out) == 2:
            break
    return np.array(out).T


def build(lib, idx):
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    alice = [[np.asarray(rays[i], complex) for i in bases[b]] for b in idx]
    return alice


def supports(alice, dirs):
    m = len(alice)
    U = [[perp_basis(a) for a in basis] for basis in alice]
    G = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(G)) == 1]
    for w in itertools.product(range(3), repeat=m):
        acc = 0
        for x in range(m):
            Y = cp.Variable((2, 2), hermitian=True)
            cons.append(Y >> 0)
            Ux = U[x][w[x]]
            acc = acc + Ux @ Y @ Ux.conj().T
        cons.append(acc == G)
    par = cp.Parameter(9)
    # objective tr(D G) with D Hermitian given by 9 real params
    obj = par[0] * cp.real(G[0, 0]) + par[1] * cp.real(G[1, 1]) + par[2] * cp.real(G[2, 2])
    k = 3
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        obj = obj + par[k] * cp.real(G[i, j]) + par[k + 1] * cp.imag(G[i, j])
        k += 2
    prob = cp.Problem(cp.Maximize(obj), cons)
    vals = []
    for D in dirs:
        # tr(D G) = sum D_ii G_ii + 2 Re(D_ij^* G_ij)... D Hermitian: tr(DG) = sum_ii D_ii G_ii + sum_{i<j} 2 Re(conj(D_ij) G_ij)
        p = [D[0, 0].real, D[1, 1].real, D[2, 2].real]
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            p += [2 * D[i, j].real, 2 * D[i, j].imag]
        par.value = np.array(p)
        try:
            prob.solve(solver=cp.CLARABEL)
            vals.append(float(prob.value) if prob.status in ('optimal', 'optimal_inaccurate') else None)
        except Exception as e:  # noqa
            vals.append(None)
    return vals


def main():
    args = sys.argv[1:]
    cls = {}
    for l in open(os.path.join(ANY, 'results', 'classify.jsonl')):
        r = json.loads(l)
        cls[(r['lib'], tuple(r['idx']))] = r
    out = open(os.path.join(HERE, 'support_check.jsonl'), 'a')
    L = gm()
    dirs = []
    for D in L:
        dirs += [D, -D]
    rng = np.random.default_rng(7)
    rnd = []
    for _ in range(8):
        X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        H = X + X.conj().T
        H = H - np.trace(H) / 3 * np.eye(3)
        rnd.append(H / np.linalg.norm(H))
    for a in range(0, len(args), 2):
        lib, idx = args[a], [int(t) for t in args[a + 1].split(',')]
        t = time.time()
        alice = build(lib, idx)
        v = supports(alice, dirs + rnd)
        r = cls[(lib, tuple(idx))]
        theirs = r.get('supports')
        diff = None
        if theirs:
            diff = max(abs(x - y) for x, y in zip(v[:16], theirs) if x is not None and y is not None)
            worse = max((x - y) for x, y in zip(v[:16], theirs) if x is not None and y is not None)
        rec = {'lib': lib, 'idx': idx, 'W_class': r['W'], 'mine': v[:16], 'theirs': theirs, 'max_abs_diff': diff,
               'max_mine_minus_theirs': worse if theirs else None, 'random_dir_supports': v[16:],
               'time': round(time.time() - t, 1)}
        print(json.dumps(rec), file=out, flush=True)


if __name__ == '__main__':
    main()
