#!/usr/bin/env python3
"""Verifier C5: independent UPPER bounds on the fractional cover number at
G = I from explicit Bob POVMs (each column is an explicit decomposition of I,
so every column is feasible by construction, no oracle needed):
  A  orthonormal bases {v1, v2, v3} with v1 a special line and v2, v3 chosen
     among special lines / perp(v1, Alice ray) (projective measurements);
  B  {P(a-perp), a a^dag} for an Alice ray a;
  C  {X on a-perp, c1 v1v1^dag, c2 v2v2^dag} with a in span(v1, v2) (solved, PSD-checked).
Then the covering LP (HiGHS) gives UB_pool >= fractional cover; a short MILP
gives an integer cover (UB on the integer cover number).
Then heuristic column generation: rank-one POVMs found by LP over the special
lines whose excluded set is heavy for the current duals (exact decomposition
of I verified for each added column).
Usage: ub_pool.py OUT.jsonl idx1,idx2,... [more configs]"""
import os
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import itertools
import json
import sys
import time

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import myoracle as MO

TOL = 1e-9


def perp(a, b):
    c = np.conj(np.cross(a, b))
    n = np.linalg.norm(c)
    return None if n < 1e-12 else c / n


def build(idx):
    rays, bases = MO.e57()
    C = MO.Config(rays, bases, idx)
    nw = len(C.words)
    # slot -> word mask
    fix = [[sum(1 << i for i, w in enumerate(C.words) if w[x] == o) for o in range(3)] for x in range(C.m)]

    def hit(v):
        h = 0
        for s, a in enumerate(C.slotvec):
            if abs(np.vdot(a, v)) < TOL:
                x, o = C.slots[s]
                h |= fix[x][o]
        return h

    def contains(a):
        h = 0
        for s, b in enumerate(C.slotvec):
            if abs(abs(np.vdot(a, b)) - 1) < TOL:
                x, o = C.slots[s]
                h |= fix[x][o]
        return h
    return C, nw, hit, contains


def popcount(m):
    return bin(m).count('1')


def pool_columns(C, hit, contains):
    cols = {}
    L = C.lines
    H = [hit(v) for v in L]

    def add(mask, desc):
        if mask and mask not in cols:
            cols[mask] = desc
    # A: orthonormal bases
    n = len(L)
    for i in range(n):
        cands = list(L) + [perp(L[i], a) for a in C.slotvec]
        for u in cands:
            if u is None or abs(np.vdot(L[i], u)) > TOL:
                continue
            if abs(abs(np.vdot(L[i], u)) - 1) < TOL:
                continue
            t = perp(L[i], u)
            m = H[i] & hit(u) & hit(t)
            add(m, ('A', i))
    # B: plane + its ray
    for a in C.distinct:
        add(contains(a) & hit(a), ('B',))
    # C: plane + two lines
    for a in C.distinct:
        ca = contains(a)
        for i in range(n):
            for j in range(i + 1, n):
                v1, v2 = L[i], L[j]
                Mx = np.array([np.vdot(v1, a) * v1, np.vdot(v2, a) * v2]).T   # columns
                c, res, rk, sv = np.linalg.lstsq(Mx, a, rcond=None)
                if rk < 2 or np.linalg.norm(Mx @ c - a) > 1e-9:
                    continue
                if abs(c.imag).max() > 1e-9 or c.real.min() < -1e-12:
                    continue
                c = c.real
                R = np.eye(3) - c[0] * np.outer(v1, v1.conj()) - c[1] * np.outer(v2, v2.conj())
                if np.linalg.eigvalsh(R).min() < -1e-9 or np.linalg.norm(R @ a) > 1e-9:
                    continue
                add(ca & H[i] & H[j], ('C',))
    return cols


def cover_lp(masks, nw):
    rows, colsi = [], []
    for j, m in enumerate(masks):
        x = m
        while x:
            low = x & -x
            rows.append(low.bit_length() - 1)
            colsi.append(j)
            x ^= low
    A = csr_matrix((np.ones(len(rows)), (rows, colsi)), shape=(nw, len(masks)))
    res = linprog(np.ones(len(masks)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    duals = -res.ineqlin.marginals if res.status == 0 else None
    return res.fun if res.status == 0 else None, res.x, duals, A


def rank1_pricing(C, hit, mu, H, nw, tries=200, rng=None):
    """Heuristic pricing: choose a candidate set of special lines (greedy on
    dual weight of the common hit set), test I in cone by LP, return heavy
    excluded sets with explicit decompositions."""
    L = C.lines
    n = len(L)
    G = np.array([np.concatenate([np.real(np.outer(v, v.conj())).ravel(), np.imag(np.outer(v, v.conj())).ravel()]) for v in L]).T
    target = np.concatenate([np.eye(3).ravel(), np.zeros(9)])
    wvec = np.array(mu)
    out = []

    def weight(m):
        s = 0.0
        x = m
        while x:
            low = x & -x
            s += wvec[low.bit_length() - 1]
            x ^= low
        return s
    Hw = [weight(h) for h in H]
    order = np.argsort(-np.array(Hw))
    for t in range(tries):
        # random greedy: start from a heavy line, add lines keeping the common set heavy
        start = order[rng.integers(0, min(n, 25))]
        S = [start]
        m = H[start]
        cand = list(range(n))
        rng.shuffle(cand)
        for q in sorted(cand, key=lambda q: -weight(m & H[q]) + 1e-3 * rng.random()):
            if q in S:
                continue
            m2 = m & H[q]
            if weight(m2) <= 1.0 + 1e-9:
                continue
            S.append(q)
            m = m2
            # test I in cone of lines S
            Gs = G[:, S]
            r = linprog(np.zeros(len(S)), A_eq=Gs, b_eq=target, bounds=(0, None), method='highs')
            if r.status == 0:
                c = r.x
                R = sum(c[k] * np.outer(L[S[k]], L[S[k]].conj()) for k in range(len(S)))
                if np.abs(R - np.eye(3)).max() < 1e-8:
                    out.append((m, ('R1', [int(z) for z in S])))
                break
            if len(S) >= 12:
                break
    return out


def run(idx, budget_s=300, seed=0):
    t0 = time.time()
    C, nw, hit, contains = build(idx)
    cols = pool_columns(C, hit, contains)
    masks = list(cols)
    v0, x, duals, A = cover_lp(masks, nw)
    rec = {'idx': idx, 'n_pool0': len(masks), 'ub_pool0': v0}
    # integer cover from pool (short MILP)
    rng = np.random.default_rng(seed)
    H = [hit(v) for v in C.lines]
    hist = [(0, v0, len(masks))]
    it = 0
    while time.time() - t0 < budget_s:
        it += 1
        new = rank1_pricing(C, hit, duals, H, nw, tries=150, rng=rng)
        added = 0
        for m, d in new:
            if m not in cols:
                cols[m] = d
                added += 1
        masks = list(cols)
        v, x, duals, A = cover_lp(masks, nw)
        hist.append((it, v, len(masks), added))
        if added == 0:
            break
    rec['ub_final'] = v
    rec['n_pool_final'] = len(masks)
    rec['cg_hist'] = hist
    # quick MILP integer cover
    try:
        res = milp(np.ones(len(masks)), constraints=[LinearConstraint(A, 1, np.inf)],
                   integrality=np.ones(len(masks)), bounds=Bounds(0, 1),
                   options={'time_limit': 60, 'presolve': True})
        rec['int_cover'] = None if res.x is None else int(round(res.fun))
        rec['int_cover_status'] = res.message
    except Exception as e:
        rec['int_cover'] = None
        rec['int_cover_status'] = repr(e)[:200]
    rec['time'] = time.time() - t0
    return rec


def worker(arg):
    return run(*arg)


if __name__ == '__main__':
    out = sys.argv[1]
    budget = float(sys.argv[2])
    cfgs = [[int(z) for z in a.split(',')] for a in sys.argv[3:]]
    from multiprocessing import Pool
    with open(out, 'a') as f, Pool(2) as P:
        for r in P.imap_unordered(worker, [(c, budget) for c in cfgs]):
            f.write(json.dumps(r) + '\n')
            f.flush()
            print(r['idx'], 'pool0', r['n_pool0'], 'ub0 %.4f' % r['ub_pool0'], 'ub_final %.4f' % r['ub_final'],
                  'pool', r['n_pool_final'], 'int', r['int_cover'], '%.0fs' % r['time'], flush=True)
