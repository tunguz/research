"""Own column generation over the whole outer region W' (552 cuts), to see whether an
independent run reaches a Farley bound >= 5.31 (the track's log-only figure).
- columns: closures of the stored ckpt_whole_s2 columns re-verified over W' + singletons
- each iteration: LP dual mu (HiGHS) -> complete B&B pricing over T in supp(mu) with the own
  oracle -> Farley bound sum(mu)/max(1,U) (valid for any mu >= 0 given complete pricing);
  add the top-K heaviest maximal feasible sets and their images under the configuration's
  monomial symmetries (each image re-verified feasible over W' before adding).
Time-boxed; numerical.  usage: icg_whole.py CUTS OUTJSON MINUTES
"""
import heapq
import itertools
import json
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent')
from igeom import Geo, RegionOracle, load_cuts  # noqa: E402

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def symmetries(geo):
    z = [np.exp(1j * np.pi * k / 3) for k in range(6)]
    R = np.array(geo.rays)
    out = []
    for perm in itertools.permutations(range(3)):
        P = np.eye(3)[list(perm)]
        for a, b in itertools.product(range(6), repeat=2):
            U = P @ np.diag([1, z[a], z[b]])
            for conj in (False, True):
                img = (U @ (R.conj() if conj else R).T).T
                M = np.abs(R.conj() @ img.T)          # M[t, s] = |<r_t, U r_s>|
                sig = []
                ok = True
                for s in range(21):
                    t = np.nonzero(np.abs(M[:, s] - 1) < 1e-9)[0]
                    if len(t) != 1:
                        ok = False
                        break
                    sig.append(int(t[0]))
                if ok:
                    out.append(sig)
    uniq = sorted(set(tuple(s) for s in out))
    wperms = []
    for sig in uniq:
        perm = np.zeros(geo.nw, dtype=int)
        for i, w in enumerate(geo.words):
            new = [None] * 7
            for x, o in enumerate(w):
                t = sig[3 * x + o]
                new[t // 3] = t % 3
            perm[i] = geo.widx(tuple(new))
        wperms.append(perm)
    return wperms


def closure(geo, E):
    return frozenset(i for i in range(geo.nw) if (geo.elig[i] & E) == E)


def Eof(geo, T):
    E = (1 << geo.ng) - 1
    for w in T:
        E &= geo.elig[w]
    return E


def lp_dual(geo, cols):
    rows, cidx = [], []
    for j, c in enumerate(cols):
        for i in c:
            rows.append(i)
            cidx.append(j)
    A = csr_matrix((np.ones(len(rows)), (rows, cidx)), shape=(geo.nw, len(cols)))
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(geo.nw), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return float(res.fun), mu


def price(geo, orc, mu, K=10):
    ws = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    mw = [float(mu[w]) for w in ws]
    n = len(ws)
    el = [geo.elig[w] for w in ws]
    single = [orc.feasible(el[i]) for i in range(n)]
    pair = np.zeros((n, n), dtype=bool)
    for i in range(n):
        for j in range(i + 1, n):
            if single[i] and single[j]:
                pair[i, j] = pair[j, i] = orc.feasible(el[i] & el[j])
    best = [0.0]
    heap = []          # (weight, E) top-K feasible E with weight > 1
    seenE = set()

    def record(E, wt):
        if wt > 1 + 1e-7 and E not in seenE:
            seenE.add(E)
            if len(heap) < K:
                heapq.heappush(heap, (wt, E))
            elif wt > heap[0][0]:
                heapq.heapreplace(heap, (wt, E))

    def rec(i, E, wt, cand):
        if wt > best[0]:
            best[0] = wt
        record(E, wt)
        cand = [j for j in cand if j >= i]
        if not cand:
            return
        thr = 1.0 if len(heap) < K else heap[0][0]
        if wt + sum(mw[j] for j in cand) <= thr + 1e-9:
            return
        j = cand[0]
        rest = cand[1:]
        E2 = E & el[j]
        if E2 == E:
            rec(j + 1, E, wt + mw[j], [k for k in rest if pair[j, k]])
            return
        if orc.feasible(E2):
            rec(j + 1, E2, wt + mw[j], [k for k in rest if pair[j, k]])
        rec(j + 1, E, wt, rest)

    full = (1 << geo.ng) - 1
    rec(0, full, 0.0, [i for i in range(n) if single[i]])
    return best[0], sorted(heap, reverse=True), n


def main():
    cutsf, outf, minutes = sys.argv[1], sys.argv[2], float(sys.argv[3])
    t0 = time.time()
    geo = Geo()
    orc = RegionOracle(geo, cuts=load_cuts(cutsf), mode='ball', r=10.0, tol=1e-7)
    wperms = symmetries(geo)
    ck = json.load(open(D + '/ckpt_whole_s2.json'))
    cols = set()
    for h in ck['cols']:
        c = int(h, 16)
        E = Eof(geo, [i for i in range(geo.nw) if (c >> i) & 1])
        if orc.feasible(E):
            cols.add(closure(geo, E))
    cols |= {frozenset([i]) for i in range(geo.nw)}
    hist = []
    best_lb = 0.0
    log = open(outf.replace('.json', '.log'), 'w')
    print(json.dumps({'n_symmetries': len(wperms), 'init_cols': len(cols), 'time': round(time.time() - t0, 1)}), file=log, flush=True)
    it = 0
    while time.time() - t0 < minutes * 60:
        cl = list(cols)
        val, mu = lp_dual(geo, cl)
        U, top, nsup = price(geo, orc, mu)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        added = 0
        for wt, E in top:
            base = closure(geo, E)
            for p in wperms:
                img = frozenset(int(p[i]) for i in base)
                if img in cols:
                    continue
                if orc.feasible(Eof(geo, img)):
                    cols.add(img)
                    added += 1
        rec = {'iter': it, 'restricted_lp': val, 'U': U, 'farley': lb, 'best_lb': best_lb, 'support': nsup,
               'top_weights': [round(t[0], 4) for t in top[:5]], 'added': added, 'ncols': len(cols),
               'oracle_calls': orc.calls, 'time': round(time.time() - t0, 1),
               'mu': {str(i): float(v) for i, v in enumerate(mu) if v > 1e-12}}
        hist.append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k != 'mu'}), file=log, flush=True)
        json.dump({'best_lb': best_lb, 'hist': hist}, open(outf, 'w'))
        if U <= 1 + 1e-7 or added == 0:
            break
        it += 1
    print(json.dumps({'done': True, 'best_lb': best_lb, 'time': round(time.time() - t0, 1)}), file=log, flush=True)


if __name__ == '__main__':
    main()
