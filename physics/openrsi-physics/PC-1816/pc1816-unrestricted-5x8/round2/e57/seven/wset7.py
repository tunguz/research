#!/usr/bin/env python3
"""Admissible marginals W for configurations alive at G = I/3:
W = {G >= 0, tr G = 1 : every Alice word is excludable at G}
  = {G : tr G = 1, G in K_w = sum_x PSD(a_{x,w_x}^perp) for every word w}.
Question: is W larger than {I/3}?

For each of the 16 directions +-D_k (D_k an orthonormal basis of traceless
Hermitian 3x3 matrices) we compute ext(D) = max_{G in W} tr(D G) by a
cutting-plane loop: maximise over a relaxation W_S (words in S only), test
every word at the maximiser G* (depth-first with prefix pruning, single-word
dual of wordsdp.py at state G*), add the violated words to S, repeat until
G* violates no word.  Then ext(D) is the exact (numerical) extent of W in
direction D and G* is a numerically verified point of W.
W = {I/3} iff ext(+-D_k) = 0 for all k (since W is convex and contains I/3;
max tr(D_k G) = max tr(-D_k G) = 0 forces tr(D_k G) = 0 for all k).
Relaxation SDP solved with Clarabel directly (SOC form, G >= 0 is implied
by G in K_w).  Numerical.
Usage: wset7.py JOBS.json OUT.jsonl [procs]"""
import json
import os
import random
import sys
import time
from multiprocessing import Pool

import numpy as np

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'search'))
TOL_DEAD = 1e-7
EXT_TOL = 1e-5


def coords(M):
    out = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    for (k, l) in ((0, 1), (0, 2), (1, 2)):
        out += [M[k, l].real, M[k, l].imag]
    return np.array(out)


def gellmann():
    """Orthonormal (Frobenius) basis of traceless Hermitian 3x3 matrices."""
    D = []
    D.append(np.diag([1, -1, 0]).astype(complex) / np.sqrt(2))
    D.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(6))
    for (k, l) in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), complex); M[k, l] = M[l, k] = 1 / np.sqrt(2); D.append(M)
        M = np.zeros((3, 3), complex); M[k, l] = 1j / np.sqrt(2); M[l, k] = -1j / np.sqrt(2); D.append(M)
    return D


def plane_map(U):
    B = [np.array([[1, 0], [0, 0]], complex), np.array([[0, 0], [0, 1]], complex),
         np.array([[0, 1], [1, 0]], complex), np.array([[0, 1j], [-1j, 0]], complex)]
    return np.array([coords(U @ b @ U.conj().T) for b in B]).T     # 9x4


class Wsolver:
    def __init__(self, lib, idx):
        import library_sweep as LS
        import wordsdp as WS
        LS.init(lib)
        self.WS = WS
        self.bases = [LS.BASES[b] for b in idx]
        self.m = len(idx)
        self.T = WS.RayTable(LS.RAYS)
        self.pm = [plane_map(WS.plane_basis(r)) for r in self.T.rays]
        self.ndir = 0

    def word_rays(self, w):
        return sorted(set(self.bases[x][o] for x, o in enumerate(w)))

    def relax_max(self, S, D):
        import clarabel
        from scipy import sparse
        blocks = [self.word_rays(w) for w in S]
        nvar = 9 + sum(4 * len(b) for b in blocks)
        rowsA, bs, cones = [], [], []
        # equalities: sum_x P_x y_wx - g = 0  (9 rows per word) and trace = 1
        eqA = []
        off = 9
        socA = []
        for b in blocks:
            A = np.zeros((9, nvar))
            A[:, :9] = -np.eye(9)
            for r in b:
                A[:, off:off + 4] = self.pm[r]
                S4 = np.zeros((4, nvar))
                S4[0, off] = -1; S4[0, off + 1] = -1
                S4[1, off] = -1; S4[1, off + 1] = 1
                S4[2, off + 2] = -2
                S4[3, off + 3] = -2
                socA.append(S4)
                off += 4
            eqA.append(A)
        tr = np.zeros((1, nvar)); tr[0, :3] = 1
        Aeq = np.vstack(eqA + [tr])
        beq = np.zeros(Aeq.shape[0]); beq[-1] = 1
        A = sparse.csc_matrix(np.vstack([Aeq] + socA))
        b = np.concatenate([beq, np.zeros(4 * len(socA))])
        cones = [clarabel.ZeroConeT(Aeq.shape[0])] + [clarabel.SecondOrderConeT(4) for _ in socA]
        c = np.zeros(nvar)
        # tr(D G) with G = sum g_j EB_j
        c[:9] = -np.array([np.real(np.trace(D @ E)) for E in self.WS.EB])
        s = clarabel.DefaultSettings(); s.verbose = False
        sol = clarabel.DefaultSolver(sparse.csc_matrix((nvar, nvar)), c, A, b, cones, s).solve()
        g = np.array(sol.x[:9])
        G = self.WS.h_to_mat(g)
        return -float(sol.obj_val), G, str(sol.status)

    def violated(self, G, cap=80):
        """Words not excludable at G (value < -TOL_DEAD), most violated first."""
        cache = {}
        out = []
        m = self.m
        Gn = 3 * G / np.real(np.trace(G))

        def val(rays):
            key = frozenset(rays)
            if key not in cache:
                cache[key] = self.T.value(list(key), Gn)[0]
            return cache[key]

        def rec(x, rays, word):
            if x > 0:
                v = val(rays)
                if v >= -TOL_DEAD:
                    return
                if x == m:
                    out.append((v, tuple(word)))
                    return
            for o in range(3):
                rec(x + 1, rays + [self.bases[x][o]], word + [o])
        rec(0, [], [])
        out.sort()
        return out[:cap], len(out), len(cache)

    def extent(self, D, S, max_rounds=60):
        hist = []
        for rnd in range(max_rounds):
            val, G, st = self.relax_max(sorted(S), D)
            viol, nviol, ncalls = self.violated(G)
            hist.append([rnd, round(val, 8), st, nviol, len(S)])
            if nviol == 0:
                return val, G, hist, True
            for v, w in viol:
                S.add(w)
        return val, G, hist, False


def run(lib, idx, seed=5):
    W = Wsolver(lib, idx)
    rng = random.Random(seed)
    words = None
    S = set()
    # seed S with a few random words
    m = W.m
    for _ in range(10):
        S.add(tuple(rng.randrange(3) for _ in range(m)))
    # sanity: I/3 must be in W (alive)
    viol0, n0, _ = W.violated(np.eye(3) / 3)
    res = {'lib': lib, 'idx': list(idx), 'violations_at_I': n0, 'directions': []}
    if n0:
        res['note'] = 'not alive at I'
        return res
    Ds = gellmann()
    best = (0.0, None)
    for k, D0 in enumerate(Ds):
        for sgn in (1, -1):
            D = sgn * D0
            val, G, hist, conv = W.extent(D, S)
            ev = np.sort(np.linalg.eigvalsh(G))[::-1]
            dist = float(np.linalg.norm(G - np.eye(3) / 3))
            res['directions'].append({'k': k, 'sign': sgn, 'ext': val, 'converged': conv, 'rounds': len(hist),
                                      'dist_from_I3': dist, 'eig': ev.tolist(),
                                      'G': [[[float(z.real), float(z.imag)] for z in row] for row in G]})
            if conv and dist > best[0]:
                best = (dist, G)
    exts = [d['ext'] for d in res['directions']]
    conv = all(d['converged'] for d in res['directions'])
    res['max_ext'] = max(exts)
    res['all_converged'] = conv
    res['n_cut_words'] = len(S)
    res['W_larger_than_I3'] = bool(max(exts) > EXT_TOL and any(d['converged'] and d['ext'] > EXT_TOL for d in res['directions']))
    res['W_is_I3'] = bool(conv and max(exts) <= EXT_TOL)
    if best[1] is not None and res['W_larger_than_I3']:
        G = best[1]
        # robust witness: midpoint between I/3 and the farthest verified point
        Gm = (np.eye(3) / 3 + G) / 2
        vm, nm, _ = W.violated(Gm)
        ev = np.sort(np.linalg.eigvalsh(G))[::-1]
        amp = np.sqrt(np.maximum(ev, 0))
        res['witness'] = {'G': [[[float(z.real), float(z.imag)] for z in row] for row in G], 'eig': ev.tolist(),
                          'dist_from_I3': best[0], 'midpoint_violations': nm,
                          's1_lt_s2_plus_s3': bool(amp[0] < amp[1] + amp[2]),
                          's1_le_26_s3': bool(amp[0] <= 26 * amp[2])}
    return res


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx = arg
    t = time.time()
    try:
        r = run(lib, idx)
        r['err'] = None
    except Exception:
        import traceback
        r = {'lib': lib, 'idx': list(idx), 'err': traceback.format_exc()[-800:]}
    r['time'] = time.time() - t
    return r


def main():
    jobsf, out = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if j not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=10) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'max_ext', r.get('max_ext'),
                  'larger', r.get('W_larger_than_I3'), 'isI3', r.get('W_is_I3'), 'cuts', r.get('n_cut_words'),
                  '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
