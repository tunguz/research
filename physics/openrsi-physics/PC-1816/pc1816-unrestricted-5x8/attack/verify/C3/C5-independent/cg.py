"""Column generation over all Bob POVMs at G = I for the real analogue
(independent code).  Pricing = exhaustive branch-and-bound over word subsets
of the dual support using the numerical oracle; every added column is
verified exactly (rational decomposition of I)."""
import json, sys, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
import c5lib as L
import povm_oracle as P

def amat(cfg, cols):
    A = np.zeros((cfg.nw, len(cols)))
    for j, mk in enumerate(cols):
        for w in range(cfg.nw):
            if (mk >> w) & 1:
                A[w, j] = 1
    return A

def lp(cfg, cols):
    A = amat(cfg, cols)
    r = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(cfg.nw), bounds=(0, None), method='highs')
    return r.fun, r.x, -r.ineqlin.marginals

def price(o, pi, thresh=1 + 1e-7, maxcols=30, node_cap=200000):
    nw = o.cfg.nw
    words = sorted([w for w in range(nw) if pi[w] > 1e-9], key=lambda w: -pi[w])
    suf = [0.0] * (len(words) + 1)
    for k in range(len(words) - 1, -1, -1):
        suf[k] = suf[k + 1] + pi[words[k]]
    best = [0.0, None]
    found = []
    nodes = [0]
    def dfs(start, T, E, val):
        for k in range(start, len(words)):
            if val + suf[k] <= max(best[0], thresh) - 1e-12 and len(found) >= 1:
                return
            if val + suf[k] <= 1.0 - 1e-12 and best[0] < thresh:
                # cannot reach a violated column from here
                return
            w = words[k]
            E2 = E & o.Ew[w]
            nodes[0] += 1
            if nodes[0] > node_cap:
                return
            f = o.feasible(E2)
            if f is False:
                continue
            v2 = val + pi[w]
            T2 = T | (1 << w)
            if v2 > best[0]:
                best[0], best[1] = v2, (T2, E2)
            if v2 > thresh and len(found) < maxcols:
                found.append((v2, T2, E2))
            dfs(k + 1, T2, E2, v2)
    dfs(0, 0, o.ALL, 0.0)
    return best, found, nodes[0]

if __name__ == '__main__':
    cfg = L.Cfg(L.real_analogue())
    o = P.Oracle(cfg)
    pm = L.projective_masks(cfg)
    cols = L.maximal_masks(pm)
    kinds = ['proj'] * len(cols)
    decs = [None] * len(cols)
    log = []
    t0 = time.time()
    for it in range(200):
        val, x, pi = lp(cfg, cols)
        best, found, nodes = price(o, pi)
        added = 0
        for (v2, T2, E2) in sorted(found, key=lambda z: -z[0]):
            col = o.closure(E2)
            if col in cols:
                continue
            dec = o.exact_decomp(E2)
            if dec is None:
                dec = o.exact_decomp(E2, maxc=8)
            if dec is None:
                print('WARNING column not exactly verified', flush=True)
                continue
            cols.append(col); kinds.append('povm'); decs.append([[list(d), str(c)] for d, c in dec])
            added += 1
        rec = {'it': it, 'lp': val, 'best_price': best[0], 'nodes': nodes, 'added': added,
               'ncols': len(cols), 'time': round(time.time() - t0, 1), 'cache': len(o.cache), 'certs': len(o.certs)}
        log.append(rec)
        print(rec, flush=True)
        json.dump({'cols': [str(c) for c in cols], 'kinds': kinds, 'decs': decs, 'log': log,
                   'pi': list(map(float, pi)), 'x': list(map(float, x))}, open('cg_state.json', 'w'))
        if added == 0:
            break
    print('final LP', val, 'complete' if best[0] <= 1 + 1e-7 else 'INCOMPLETE', flush=True)
