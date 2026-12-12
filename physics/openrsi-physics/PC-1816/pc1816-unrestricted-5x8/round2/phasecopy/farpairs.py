#!/usr/bin/env python3
"""Search for an any-state bound via pairs whose cones stay far from I/3.

For each pair of words from a pool: d(pair) = min ||G - I/3||_F over
G in C({w1, w2}), tr G = 1 (direct Clarabel SOCP; PSD of G is implied by the
cone).  Pairs with d larger than the radius of W (max ||G - I/3||_F over the
wext sample points, times a safety factor) are W-incompatible candidates; a
greedy anticlique among them is then certified exactly with pairW
certificates (do_pairsW lazy cutting loop + cert_gen).
Usage: farpairs.py SEED A B --tag TAG [--pool 300] [--factor 1.3]
"""
import argparse
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import fastcone as FCN  # noqa: E402
import cert_gen as CG  # noqa: E402
import do_pairsW as DW  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def dist_to_I3(lines, planes):
    """min ||G - I/3||_F, G = sum c v v^dag + sum U X U^dag, tr G = 1."""
    import clarabel
    nL, nP = len(lines), len(planes)
    n = nL + 4 * nP + 1                       # + t
    cols = [FCN.herm_vec(np.outer(v, v.conj()))[:, None] for v in lines] + [FCN.plane_cols(U) for U in planes]
    M = np.hstack(cols) if cols else np.zeros((9, 0))     # 9 x (n-1): herm coords of G
    W = np.diag([1, 1, 1] + [np.sqrt(2)] * 6)
    g0 = FCN.herm_vec(np.eye(3) / 3)
    blocks, b, cones = [], [], []
    # trace = 1
    trrow = np.zeros((1, n)); trrow[0, :n - 1] = M[0] + M[1] + M[2]
    blocks.append(sp.csc_matrix(trrow)); b.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1))
    if nL:
        blk = sp.hstack([-sp.identity(nL), sp.csc_matrix((nL, n - nL))])
        blocks.append(blk); b.append(np.zeros(nL)); cones.append(clarabel.NonnegativeConeT(nL))
    T = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], dtype=float)
    for p in range(nP):
        row = sp.lil_matrix((4, n)); row[:, nL + 4 * p: nL + 4 * p + 4] = -T
        blocks.append(row.tocsc()); b.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
    # (t, W (M x - g0)) in SOC
    row = np.zeros((10, n)); row[0, n - 1] = -1; row[1:, :n - 1] = -W @ M
    blocks.append(sp.csc_matrix(row)); bb = np.zeros(10); bb[1:] = -W @ g0; b.append(bb)
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.vstack(blocks).tocsc()
    q = np.zeros(n); q[-1] = 1
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, A, np.concatenate(b), cones, st).solve()
    S = clarabel.SolverStatus
    if sol.status in (S.Solved, S.AlmostSolved):
        return float(sol.x[-1])
    if sol.status in (S.PrimalInfeasible, S.AlmostPrimalInfeasible):
        return float('inf')
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--tag', required=True)
    ap.add_argument('--pool', type=int, default=300)
    ap.add_argument('--factor', type=float, default=1.3)
    ap.add_argument('--minutes', type=float, default=25)
    args = ap.parse_args()
    t0 = time.time()
    EC = CG.ExactClass(args.seed, (args.a, args.b))
    C = Config(EC.al)
    nb = len(C.words)
    wx = json.load(open(os.path.join(CM.HERE, 'data', 'wext_%s.json' % args.tag)))
    pts = [np.array([[complex(*z) for z in row] for row in P]) for P in wx['points']]
    rW = max(np.linalg.norm(P / np.trace(P).real - np.eye(3) / 3) for P in pts)
    thr = args.factor * rW
    cone0 = FCN.FastCone(C, None)
    elig = [FCN.word_elig(cone0, w) for w in range(nb)]
    ngen = np.array([bin(e).count('1') for e in elig])
    rng = np.random.default_rng(0)
    pool = [int(w) for w in np.argsort(ngen + rng.uniform(0, 1, nb))[:args.pool]]
    far = {}
    for u, w in itertools.combinations(pool, 2):
        E = elig[u] & elig[w]
        idx = [g for g in range(len(cone0.masks)) if (E >> g) & 1]
        Ls = [cone0.lines[g] for g in idx if g < cone0.nl]
        Ps = [cone0.planes[g - cone0.nl] for g in idx if g >= cone0.nl]
        d = dist_to_I3(Ls, Ps) if idx else float('inf')
        far[(u, w)] = d
    nfar = sum(1 for d in far.values() if d is not None and d > thr)
    print('W radius %.4f threshold %.4f pairs %d far %d  %.0fs' % (rW, thr, len(far), nfar, time.time() - t0), flush=True)
    # greedy anticlique in the far graph
    def isfar(u, w):
        d = far.get((u, w), far.get((w, u)))
        return d is not None and d > thr
    best = []
    for t in range(300):
        order = pool[:] if t == 0 else list(rng.permutation(pool))
        ch = []
        for w in order:
            if all(isfar(w, u) for u in ch):
                ch.append(w)
        if len(ch) > len(best):
            best = ch
    print('far anticlique', len(best), best, flush=True)
    out = {'kind': 'pairW', 'name': 'farpairs %s' % args.tag, **CG.class_header(EC), 'W_radius_samples': rW,
           'threshold': thr, 'pool': len(pool), 'far_pairs': nfar}
    # exact pairW certificates
    certs = []
    ok = True
    for u, w in itertools.combinations(sorted(best), 2):
        pw = (C.words[u], C.words[w])
        res, S, rounds = DW.w_test_pair(EC, C, pw, [], rng)
        cert = None
        if res is True:
            cert, info = CG.certify(EC, [C.words[x] for x in S], pair_words=pw, at_I=False)
        print('pair', u, w, res, rounds, cert is not None, '%.0fs' % (time.time() - t0), flush=True)
        if cert is None:
            ok = False
            break
        certs.append(cert)
        if time.time() - t0 > args.minutes * 60:
            ok = False
            break
    if ok and len(best) >= 2:
        out.update({'anticlique': sorted(best), 'words': [list(map(int, C.words[x])) for x in sorted(best)],
                    'pairs': certs, 'lower_bound_settings': len(best)})
        json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pairsW_%s.json' % args.tag), 'w'))
    out['time'] = round(time.time() - t0, 1)
    json.dump({k: v for k, v in out.items() if k != 'pairs'}, open(os.path.join(CM.HERE, 'data', 'farpairs_%s.json' % args.tag), 'w'))
    print(json.dumps({k: out.get(k) for k in ('W_radius_samples', 'threshold', 'far_pairs', 'lower_bound_settings', 'time')}))


if __name__ == '__main__':
    main()
