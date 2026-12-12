#!/usr/bin/env python3
"""Numerical check (own formulation, direct Clarabel SOCP) that the certified
points G of the pointsG files lie in W, i.e. every single Alice word is
excludable at G:  G in sum_{a in w} PSD(a^perp).

For each word w: maximise t s.t. sum_a E_a Y_a E_a^dag = G, Y_a - t I_2 >= 0,
where E_a is an orthonormal basis of a^perp and Y_a is 2x2 Hermitian.
(2x2 Hermitian Y >= tI  <=>  (y1+y2-2t, y1-y2, 2 y3, 2 y4) in SOC_4.)
t* >= 0  <=>  w excludable at G.  min_w t* is reported per point
(numerical; label: numerical).

Usage: python wcheck.py OUT.json MAXPTS file1.json [file2.json ...]
MAXPTS = max number of distinct points per file (chosen: I/3 if present,
the smallest-lambda_min points, then spread by label order).
"""
import json
import math
import os
import sys
import time
from itertools import product

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np
import scipy.sparse as sp
import clarabel

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zcheck as Z  # only for the exact configuration rebuild (my own code)

W = complex(-0.5, math.sqrt(3) / 2)


def cvec(v):
    return np.array([t[0] + t[1] * W for t in v], dtype=complex)


def herm_to_vec9(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 2].real, M[1, 2].real,
                     M[0, 1].imag, M[0, 2].imag, M[1, 2].imag])


def ray_map(a):
    a = a / np.linalg.norm(a)
    P = np.eye(3) - np.outer(a, a.conj())
    w, V = np.linalg.eigh(P)
    E = V[:, w > 0.5]  # 3x2 orthonormal basis of a^perp
    assert E.shape == (3, 2)
    basis = [np.array([[1, 0], [0, 0]], dtype=complex), np.array([[0, 0], [0, 1]], dtype=complex),
             np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, 1j], [-1j, 0]], dtype=complex)]
    Mcols = [herm_to_vec9(E @ B @ E.conj().T) for B in basis]
    return np.array(Mcols).T  # 9 x 4


def solve_word(maps, g):
    m = len(maps)
    n = 4 * m + 1
    Aeq = np.hstack(maps + [np.zeros((9, 1))])
    rows = [Aeq]
    soc = np.zeros((4 * m, n))
    for k in range(m):
        r = 4 * k
        c = 4 * k
        soc[r, c] = -1; soc[r, c + 1] = -1; soc[r, n - 1] = 2
        soc[r + 1, c] = -1; soc[r + 1, c + 1] = 1
        soc[r + 2, c + 2] = -2
        soc[r + 3, c + 3] = -2
    A = sp.csc_matrix(np.vstack([Aeq, soc]))
    b = np.concatenate([g, np.zeros(4 * m)])
    q = np.zeros(n); q[-1] = -1.0
    P = sp.csc_matrix((n, n))
    cones = [clarabel.ZeroConeT(9)] + [clarabel.SecondOrderConeT(4) for _ in range(m)]
    s = clarabel.DefaultSettings()
    s.verbose = False
    s.tol_gap_abs = 1e-10
    s.tol_gap_rel = 1e-10
    s.tol_feas = 1e-10
    solver = clarabel.DefaultSolver(P, q, A, b, cones, s)
    sol = solver.solve()
    st = str(sol.status)
    if 'Solved' in st and 'Almost' not in st:
        return float(sol.x[-1]), st
    if 'Infeasible' in st:
        return -1.0, st
    return float(sol.x[-1]) if sol.x is not None else float('nan'), st


def main():
    out = sys.argv[1]
    maxpts = int(sys.argv[2])
    files = sys.argv[3:]
    results = []
    for f in files:
        t0 = time.time()
        cert = json.load(open(f))
        cols, bases = Z.build_config(cert)
        m = len(bases)
        rays = [[cvec(bases[x][o]) for o in range(3)] for x in range(m)]
        maps = [[ray_map(rays[x][o]) for o in range(3)] for x in range(m)]
        pts = [P for P in cert['points'] if P.get('lower_bound_settings') is not None]
        seen = {}
        for P in pts:
            seen.setdefault(json.dumps(P['G']), P)
        distinct = list(seen.values())
        # selection: smallest lambda_min first, then label order
        def lmin(P):
            return min(P['eig'])
        order = sorted(distinct, key=lmin)
        sel = order[:maxpts]
        recs = []
        for P in sel:
            Gf = Z.parse_matrix(P['G'])
            G = np.array([[float(p) + float(q) * W for (p, q) in row] for row in Gf])
            g = herm_to_vec9(G)
            worst = (float('inf'), None, None)
            nbad = 0
            statuses = {}
            for w in product(range(3), repeat=m):
                t, st = solve_word([maps[x][o] for x, o in enumerate(w)], g)
                statuses[st] = statuses.get(st, 0) + 1
                if t < worst[0]:
                    worst = (t, list(w), st)
                if t < -1e-7:
                    nbad += 1
            recs.append({'label': P['label'], 'eig': P['eig'], 'min_t': worst[0], 'worst_word': worst[1],
                         'worst_status': worst[2], 'n_words_not_excludable(t<-1e-7)': nbad,
                         'statuses': statuses})
            print('%s %-22s lmin=%.4f  min_t=%.3e  nbad=%d  %s' % (os.path.basename(f), P['label'], min(P['eig']),
                                                                 worst[0], nbad, statuses), flush=True)
        results.append({'file': os.path.basename(f), 'name': cert['name'], 'm': m,
                        'n_distinct_points': len(distinct), 'n_checked': len(sel), 'points': recs,
                        'time_s': round(time.time() - t0, 1)})
        json.dump(results, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
