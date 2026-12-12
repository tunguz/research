#!/usr/bin/env python3
"""Positive controls on Cabello's five bases (5x9 game) at G = I/3:
 (1) the kit's generic all-POVM column generation (search/povm_check) must give 9
     (fractional cover; integer cover 9 in the archived results);
 (2) the independent pair test of indep.py on Cabello's words: maximum clique of
     pairwise-incompatible words (a lower bound on the cover number).
Output: control_cabello.json"""
import itertools
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
from indep import dual_sep, hv, plane_basis, same_ray, perp  # noqa: E402
from near_dirs import bitset_clique  # noqa: E402


def cabello_alice():
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
    def flip(v, k):
        v = v.copy(); v[k] = -v[k]; return v
    return [list(np.eye(3, dtype=complex)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'both'
    out = {}
    alice = cabello_alice()
    rays = [[np.asarray(a, complex) / np.linalg.norm(a) for a in B] for B in alice]
    words = list(itertools.product(range(3), repeat=5))
    G = np.eye(3) / 3
    if mode in ('both', 'clique'):
        t0 = time.time()
        n = len(words)
        def gens(i, j):
            R1 = [rays[x][words[i][x]] for x in range(5)]
            R2 = [rays[x][words[j][x]] for x in range(5)]
            lines, planes = [], []
            for a in R1:
                for b in R2:
                    if same_ray(a, b):
                        if not any(same_ray(a, p) for p in planes):
                            planes.append(a)
                    else:
                        v = perp(a, b)
                        if not any(same_ray(v, u) for u in lines):
                            lines.append(v)
            Lr = np.array([hv(np.outer(v, v.conj())) for v in lines]) if lines else np.zeros((0, 9))
            Pb = []
            for a in planes:
                U = plane_basis(a)
                u1, u2 = U[:, 0], U[:, 1]
                A = np.outer(u2, u1.conj())
                Pb.append((U, np.array([hv(np.outer(u1, u1.conj())), hv(np.outer(u2, u2.conj())),
                                        hv((A + A.conj().T) / 2), hv((A - A.conj().T) / 2j)])))
            return Lr, Pb
        adj = [[False] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                Lr, Pb = gens(i, j)
                st, val, cert, d, z = dual_sep(Lr, Pb, G)
                if cert < -1e-9:
                    adj[i][j] = adj[j][i] = True
        best, complete = bitset_clique(n, adj, tlim_s=300)
        out['indep_clique'] = {'n_words': n, 'max_clique': len(best), 'complete': complete,
                               'words': [list(words[i]) for i in best], 'time': round(time.time() - t0, 1)}
        print('indep clique', out['indep_clique'], flush=True)
    if mode in ('both', 'cg'):
        import povm_check as PC
        t0 = time.time()
        r = PC.column_generation(alice, G=None, verbose=False)
        out['kit_column_generation'] = {'result': str(r)[:400], 'time': round(time.time() - t0, 1)}
        print('kit CG', out['kit_column_generation'], flush=True)
    fn = os.path.join(HERE, 'control_cabello_%s.json' % mode)
    json.dump(out, open(fn, 'w'), indent=1)


if __name__ == '__main__':
    main()
