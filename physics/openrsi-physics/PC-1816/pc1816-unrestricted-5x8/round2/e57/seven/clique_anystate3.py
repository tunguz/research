#!/usr/bin/env python3
"""Faster search for 7-cliques that stay pairwise incompatible over all of W
(numerical; candidates for anystate_certs.py).  Same test as
clique_anystate2.py, but the W_S part of the conic program is assembled once
(sparse) and reused for every pair; pool = G = I clique + supports of known
dual vectors + random words.
Usage: clique_anystate3.py OUT.jsonl JOBS.json [procs] [pool] [seconds]"""
import itertools
import json
import os
import random
import sys
import time
from multiprocessing import Pool

import numpy as np

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
D_TOL = 1e-6


class WPart:
    """Sparse constraints for G in W_S, tr G = 1: variables g(9) | y blocks."""
    def __init__(self, Wsv, S):
        from scipy import sparse
        self.S = sorted(S)
        blocks = [Wsv.word_rays(w) for w in self.S]
        nY = sum(4 * len(b) for b in blocks)
        self.nvar = 9 + nY
        er, ec, ev = [], [], []          # equality rows
        sr, sc, sv = [], [], []          # soc rows
        row = 0
        off = 9
        srow = 0
        for b in blocks:
            for i in range(9):
                er.append(row + i); ec.append(i); ev.append(-1.0)
            for r in b:
                P = Wsv.pm[r]
                for i in range(9):
                    for j in range(4):
                        if P[i, j] != 0:
                            er.append(row + i); ec.append(off + j); ev.append(P[i, j])
                for (ri, cj, val) in ((0, 0, -1), (0, 1, -1), (1, 0, -1), (1, 1, 1), (2, 2, -2), (3, 3, -2)):
                    sr.append(srow + ri); sc.append(off + cj); sv.append(val)
                srow += 4
                off += 4
            row += 9
        for j in range(3):
            er.append(row); ec.append(j); ev.append(1.0)
        row += 1
        self.neq = row
        self.nsoc = srow // 4
        self.Aeq = sparse.csr_matrix((ev, (er, ec)), shape=(row, self.nvar))
        self.Asoc = sparse.csr_matrix((sv, (sr, sc)), shape=(srow, self.nvar))


def pair_dist(Wsv, wp, lines, planes):
    import clarabel
    from scipy import sparse
    import wset7
    nL, nP = len(lines), len(planes)
    n0 = wp.nvar
    oc, ox = n0, n0 + nL
    ot = ox + 4 * nP
    nvar = ot + 1
    scale = np.array([1, 1, 1] + [np.sqrt(2)] * 6)
    D = np.zeros((10, nvar)); D[0, ot] = -1
    D[1:, :9] = -np.diag(scale)
    for q, v in enumerate(lines):
        D[1:, oc + q] = scale * wset7.coords(np.outer(v, v.conj()))
    soc2 = []
    for q, a in enumerate(planes):
        D[1:, ox + 4 * q: ox + 4 * q + 4] = scale[:, None] * Wsv.pm[a]
        S4 = np.zeros((4, nvar)); o = ox + 4 * q
        S4[0, o] = -1; S4[0, o + 1] = -1; S4[1, o] = -1; S4[1, o + 1] = 1; S4[2, o + 2] = -2; S4[3, o + 3] = -2
        soc2.append(S4)
    pad = lambda M: sparse.hstack([M, sparse.csr_matrix((M.shape[0], nvar - n0))])
    mats = [pad(wp.Aeq)]
    bs = [np.zeros(wp.neq)]
    bs[0][-1] = 1.0
    cones = [clarabel.ZeroConeT(wp.neq)]
    if nL:
        N = sparse.csr_matrix((-np.ones(nL), (np.arange(nL), oc + np.arange(nL))), shape=(nL, nvar))
        mats.append(N); bs.append(np.zeros(nL)); cones.append(clarabel.NonnegativeConeT(nL))
    mats.append(sparse.csr_matrix(D)); bs.append(np.zeros(10)); cones.append(clarabel.SecondOrderConeT(10))
    mats.append(pad(wp.Asoc)); bs.append(np.zeros(4 * wp.nsoc)); cones += [clarabel.SecondOrderConeT(4)] * wp.nsoc
    for S4 in soc2:
        mats.append(sparse.csr_matrix(S4)); bs.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
    A = sparse.vstack(mats).tocsc()
    b = np.concatenate(bs)
    c = np.zeros(nvar); c[ot] = 1
    s = clarabel.DefaultSettings(); s.verbose = False
    sol = clarabel.DefaultSolver(sparse.csc_matrix((nvar, nvar)), c, A, b, cones, s).solve()
    G = Wsv.WS.h_to_mat(np.array(sol.x[:9]))
    return float(sol.obj_val), G, str(sol.status)


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, clique, mus, pool_n, tcap = arg
    import wset7
    import clique_anystate as CA
    import clique_lb as CL
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx)}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        m = Wsv.m
        words = list(itertools.product(range(3), repeat=m))
        rng = random.Random(43)
        S = set(tuple(w) for w in clique)
        for _ in range(10):
            S.add(tuple(rng.randrange(3) for _ in range(m)))
        for D0 in wset7.gellmann():
            for sgn in (1, -1):
                Wsv.extent(sgn * D0, S)
        wp = WPart(Wsv, S)
        pool = [tuple(w) for w in clique]
        for lst in mus or []:
            for w, v in lst:
                if tuple(words[w]) not in pool and len(pool) < pool_n // 2:
                    pool.append(tuple(words[w]))
        while len(pool) < pool_n:
            w = tuple(rng.randrange(3) for _ in range(m))
            if w not in pool:
                pool.append(w)
        stat = {'incompatible': 0, 'compatible': 0, 'undecided': 0, 'rebuilds': 0}
        adj = {w: set() for w in pool}
        timed_out = False
        for a, b in itertools.combinations(pool, 2):
            if time.time() - t0 > tcap:
                timed_out = True
                break
            lines, planes = CA.pair_gens(Wsv.T, Wsv.bases, a, b)
            verdict = 'undecided'
            for rnd in range(20):
                d, G, st = pair_dist(Wsv, wp, lines, planes)
                if d > D_TOL and st in ('Solved', 'AlmostSolved'):
                    verdict = 'incompatible'
                    break
                viol, nviol, _ = Wsv.violated(G)
                if nviol == 0:
                    verdict = 'compatible'
                    break
                for v, w in viol:
                    S.add(w)
                wp = WPart(Wsv, S)
                stat['rebuilds'] += 1
            stat[verdict] += 1
            if verdict == 'incompatible':
                adj[a].add(b); adj[b].add(a)
        cl = CL.max_clique(adj, list(pool), 7, budget=2000000)
        rec.update({'pool': len(pool), 'status_counts': stat, 'timed_out': timed_out, 'n_cut_words': len(S),
                    'clique_on_W': [list(w) for w in cl], 'k_on_W': len(cl), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out, jobsf = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    pool_n = int(sys.argv[4]) if len(sys.argv) > 4 else 80
    tcap = float(sys.argv[5]) if len(sys.argv) > 5 else 300
    import clique_lb as CL
    mus = CL.known_mu()
    cl = {}
    for fn in ('clique7.jsonl', 'clique7_retry.jsonl'):
        for l in open(os.path.join(HERE, 'results', fn)):
            r = json.loads(l)
            if r.get('all_pairs_certified') and (r.get('k_exact') or 0) >= 7:
                cl[(r['lib'], tuple(r['idx']))] = r['clique_numeric']
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, cl[(l, i)], mus.get((l, i)), pool_n, tcap) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=5) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'k_on_W', r.get('k_on_W'), r.get('status_counts'),
                  'timed_out', r.get('timed_out'), '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
