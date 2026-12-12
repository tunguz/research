#!/usr/bin/env python3
"""Variant of alive_check.py: words whose Clarabel status is not optimal are re-solved with SCS.
Numerical side check (my own SDP formulation, cvxpy + Clarabel): for the 16
classes WITHOUT a dead certificate, is every word excludable at G = I?
(If some word were not, the claim 'every class with a word that cannot be
excluded at I has a certificate' would miss that class.)

For word w with rays a_1..a_m: maximize t s.t. X_k Hermitian, X_k a_k = 0,
X_k - t (I - a_k a_k^dag) >= 0, sum_k X_k = I.  w excludable at I iff t* >= 0.
Configurations: my exact rebuild (z3check.py), converted to floats.
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

ALIVE = [0, 1, 14, 15, 24, 31, 32, 33, 58, 95, 119, 151, 152, 154, 160, 161]


def float_config(cl):
    import z3check as Z
    seeds = json.load(open(os.path.join(Z.FAM, 'seeds_eis21.json')))
    classes = json.load(open(os.path.join(Z.PC, 'data', 'z6c_classes.json')))
    C = [c for c in classes if c['class'] == cl][0]
    seed, a, b, o = Z.parse_name(C['rep'])
    cols = Z.exact_seed(seeds[seed])[0]
    bases = Z.dedup(Z.full_config(cols, a, b)[0])
    out = []
    for B in bases:
        nb = []
        for u in B:
            v = np.array([Z.tofloat(t) for t in u])
            nb.append(v / np.linalg.norm(v))
        out.append(nb)
    return C['rep'], out


def worker(cl):
    import cvxpy as cp
    rep, bases = float_config(cl)
    m = len(bases)
    A = [cp.Parameter(3, complex=True) for _ in range(m)]
    Pp = [cp.Parameter((3, 3), hermitian=True) for _ in range(m)]
    X = [cp.Variable((3, 3), hermitian=True) for _ in range(m)]
    t = cp.Variable()
    cons = [sum(X) == np.eye(3)]
    for k in range(m):
        cons.append(X[k] @ A[k] == 0)
        cons.append(X[k] - t * Pp[k] >> 0)
    prob = cp.Problem(cp.Maximize(t), cons + [t <= 1])
    t0 = time.time()
    worst = None
    nneg = 0
    statuses = {}
    resolved = []
    rays = [[(bases[x][o]) for o in range(3)] for x in range(m)]
    for w in itertools.product(range(3), repeat=m):
        for k in range(m):
            a = rays[k][w[k]]
            A[k].value = a
            Pp[k].value = np.eye(3) - np.outer(a, a.conj())
        try:
            prob.solve(solver=cp.CLARABEL)
            st = prob.status
            val = t.value if t.value is not None else float('nan')
        except Exception as e:  # noqa: BLE001
            st = 'error:' + type(e).__name__
            val = float('nan')
        if st != 'optimal':
            # re-solve with a different solver (SCS, tight tolerances)
            try:
                prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
                st = 'clarabel_' + st + '->scs_' + prob.status
                val = t.value if t.value is not None else float('nan')
                resolved.append((float(val), list(w), st))
            except Exception as e:  # noqa: BLE001
                st = 'clarabel_' + st + '->scs_error:' + type(e).__name__
        statuses[st] = statuses.get(st, 0) + 1
        if val is None or not np.isfinite(val):
            continue
        if worst is None or val < worst[0]:
            worst = (float(val), list(w))
        if val < -1e-6:
            nneg += 1
    return {'class': cl, 'rep': rep, 'm': m, 'n_words': 3 ** m, 'min_t': worst[0] if worst else None,
            'argmin_word': worst[1] if worst else None, 'n_words_t_below_-1e-6': nneg,
            'statuses': statuses, 'resolved_min_t': min([r[0] for r in resolved], default=None), 'resolved_n': len(resolved), 'seconds': time.time() - t0}


if __name__ == '__main__':
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    res = []
    outp = os.path.join(HERE, 'alive_check2_results.json')
    with ctx.Pool(2) as pool:
        for r in pool.imap_unordered(worker, ALIVE):
            res.append(r)
            print(json.dumps(r), flush=True)
            json.dump(sorted(res, key=lambda x: x['class']), open(outp, 'w'), indent=1)
    print('done', len(res))
