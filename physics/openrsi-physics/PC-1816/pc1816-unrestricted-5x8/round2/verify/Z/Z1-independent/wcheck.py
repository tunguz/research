#!/usr/bin/env python3
"""Numerical re-check (own formulation) that the sample points of
certs/pointsG_target.json lie in W for the target eis21_24:Z6c_13_o6.

For each point G (trace 1) and each of the 3^7 words w, solve the max-margin
problem
    max s  s.t.  sum_{x} B_x X_x B_x^dag = G,  X_x - s I_2 >= 0   (x = 0..6)
where B_x is an orthonormal basis (3x2) of a_x^perp, a_x the ray of w in
setting x.  G is in C({w}) (w excludable by one Bob setting) iff s* >= 0;
s* > 0 means G is interior to C({w}) with margin s*.  Each 2x2 block is a
4-dimensional second-order cone; solved by Clarabel through its own Python
API (formulation written here, not the track's fastcone.py).  The words with
the smallest margins are re-solved with SCS (different solver) and the
Clarabel primal solution is checked a posteriori (eigenvalues of X_x,
residual).

Usage: python -B wcheck.py [--points a,b,...]   -> wcheck.json, wcheck.log
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
PTS = os.path.join(ROOT, 'round2', 'phasecopy', 'certs', 'pointsG_target.json')
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_eis.json')
TARGET = 'eis21_24:Z6c_13_o6'


def to_c(e):
    from fractions import Fraction as Fr
    p, q = Fr(str(e[0])), Fr(str(e[1]))
    return complex(float(p) - float(q) / 2, float(q) * 3 ** 0.5 / 2)


def vec9(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real, M[0, 1].real, M[0, 1].imag,
                     M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def perp_onb(a):
    a = a / np.linalg.norm(a)
    # orthonormal basis of {v : v^dag a = 0}
    P = np.eye(3) - np.outer(a, a.conj())
    w, V = np.linalg.eigh(P)
    B = V[:, w > 0.5]
    assert B.shape == (3, 2)
    assert np.allclose(B.conj().T @ a, 0, atol=1e-12)
    return B


def ray_blocks(a):
    B = perp_onb(a)
    b1, b2 = B[:, 0], B[:, 1]
    M1 = np.outer(b1, b1.conj())
    M2 = np.outer(b2, b2.conj())
    M3 = np.outer(b1, b2.conj()) + np.outer(b2, b1.conj())
    M4 = 1j * (np.outer(b1, b2.conj()) - np.outer(b2, b1.conj()))
    return B, np.stack([vec9(M) for M in (M1, M2, M3, M4)], axis=1)   # 9 x 4


def build_solver_data(blocks, g):
    n = 1 + 4 * len(blocks)
    Aeq = np.zeros((9, n))
    for x, Bk in enumerate(blocks):
        Aeq[:, 1 + 4 * x:5 + 4 * x] = Bk
    Asoc = np.zeros((4 * len(blocks), n))
    for x in range(len(blocks)):
        r = 4 * x
        c = 1 + 4 * x
        # slack = -(A z) = (x11 + x22 - 2 s, x11 - x22, 2 re, 2 im)
        Asoc[r, 0] = 2.0
        Asoc[r, c] = -1.0
        Asoc[r, c + 1] = -1.0
        Asoc[r + 1, c] = -1.0
        Asoc[r + 1, c + 1] = 1.0
        Asoc[r + 2, c + 2] = -2.0
        Asoc[r + 3, c + 3] = -2.0
    A = sp.csc_matrix(np.vstack([Aeq, Asoc]))
    b = np.concatenate([g, np.zeros(4 * len(blocks))])
    q = np.zeros(n)
    q[0] = -1.0
    P = sp.csc_matrix((n, n))
    cones = [clarabel.ZeroConeT(9)] + [clarabel.SecondOrderConeT(4) for _ in blocks]
    return P, q, A, b, cones


def solve_clarabel(blocks, g):
    P, q, A, b, cones = build_solver_data(blocks, g)
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10
    st.tol_gap_rel = 1e-10
    st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(P, q, A, b, cones, st).solve()
    return str(sol.status), np.array(sol.x)


def solve_scs(blocks, g):
    import scs
    P, q, A, b, cones = build_solver_data(blocks, g)
    data = {'P': P, 'A': A, 'b': b, 'c': q}
    cone = {'z': 9, 'q': [4] * len(blocks)}
    sol = scs.solve(data, cone, verbose=False, eps_abs=1e-10, eps_rel=1e-10, max_iters=200000)
    return sol['info']['status'], np.array(sol['x'])


def posteriori(Bs, x, G):
    """rebuild X_x from the solution, min eigenvalue and residual of the decomposition."""
    S = np.zeros((3, 3), dtype=complex)
    mins = []
    for k, B in enumerate(Bs):
        x11, x22, re, im = x[1 + 4 * k:5 + 4 * k]
        X = np.array([[x11, re + 1j * im], [re - 1j * im, x22]])
        mins.append(np.linalg.eigvalsh(X).min())
        S += B @ X @ B.conj().T
    return float(min(mins)), float(np.abs(S - G).max())


def main():
    sel = None
    if '--points' in sys.argv:
        sel = sys.argv[sys.argv.index('--points') + 1].split(',')
    t0 = time.time()
    logf = open(os.path.join(HERE, 'wcheck.log'), 'a')

    def log(s):
        print(s, flush=True)
        logf.write(s + '\n')
        logf.flush()

    cfg = {c['name']: c for c in json.load(open(CFG))}
    al = [[np.array([complex(*z) for z in v]) for v in B] for B in cfg[TARGET]['alice']]
    m = len(al)
    rb = {(x, o): ray_blocks(al[x][o]) for x in range(m) for o in range(3)}
    words = list(itertools.product(range(3), repeat=m))
    pts = json.load(open(PTS))['points']
    out_path = os.path.join(HERE, 'wcheck.json')
    res = json.load(open(out_path)) if os.path.exists(out_path) else {}
    for P in pts:
        lab = P['label']
        if sel and lab not in sel:
            continue
        if lab in res:
            continue
        G = np.array([[to_c(e) for e in row] for row in P['G']])
        g = vec9(G)
        svals = np.empty(len(words))
        stats = {}
        for i, w in enumerate(words):
            blocks = [rb[(x, o)][1] for x, o in enumerate(w)]
            st, xs = solve_clarabel(blocks, g)
            stats[st] = stats.get(st, 0) + 1
            svals[i] = xs[0] if len(xs) else np.nan
        order = np.argsort(svals)
        low = []
        for i in order[:5]:
            w = words[i]
            blocks = [rb[(x, o)][1] for x, o in enumerate(w)]
            Bs = [rb[(x, o)][0] for x, o in enumerate(w)]
            st, xs = solve_clarabel(blocks, g)
            mn, resid = posteriori(Bs, xs, G)
            st2, xs2 = solve_scs(blocks, g)
            low.append({'word': list(w), 's_clarabel': float(xs[0]), 'post_min_eig_X': mn, 'post_residual': resid,
                        'scs_status': st2, 's_scs': float(xs2[0])})
        r = {'eig': np.linalg.eigvalsh(G).tolist(), 'status_counts': stats, 'min_s': float(np.nanmin(svals)),
             'n_s_negative': int(np.sum(svals < 0)), 'n_s_below_1e-6': int(np.sum(svals < 1e-6)),
             'n_nan': int(np.sum(np.isnan(svals))), 'lowest': low}
        res[lab] = r
        json.dump(res, open(out_path, 'w'), indent=1)
        log('%-18s eig %s  min s* %.3e  (#s<0: %d, #s<1e-6: %d)  SCS on lowest: %s  post: minEig %.2e resid %.1e  status %s  %.0fs' % (
            lab, np.round(r['eig'], 4), r['min_s'], r['n_s_negative'], r['n_s_below_1e-6'],
            ['%.3e' % d['s_scs'] for d in low[:2]], low[0]['post_min_eig_X'], low[0]['post_residual'], stats, time.time() - t0))


if __name__ == '__main__':
    main()
