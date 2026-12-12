#!/usr/bin/env python3
"""S4: adversarial search over the WHOLE region ball(r=1/5) n W'(cert cuts) for a
weighted-word set T that one Bob setting excludes at SOME state of the region:
  exists G, Tr G = 1, ||3G - I||_F <= 1/5, Tr(H_i G) >= 0 (all certificate cuts),
  G = sum_l c_l v_l v_l^+ (c >= 0; lines hitting every word of T, plus sampled
  rank-one terms inside planes a^perp of rays common to T).
Branch and bound (words by decreasing weight) maximising the weight of T, with
SOCP feasibility (cvxpy + Clarabel).  The certificate claims every such T has
weight <= 212; a feasible T of larger weight would refute it (then to be checked
exactly).  Numerical; inner approximation of C(T); node and time caps logged.
Usage: region_search.py CERT.json OUT.json [time_cap_s]
"""
import json
import sys
import time

import numpy as np
import cvxpy as cp

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from indep_check import build_configuration, special_lines, read_matrix, from_ab, e_check, parallel  # noqa: E402


def to_c(x):
    return complex(x[0] / 2.0, x[1] * np.sqrt(3) / 2.0)


def hvec(X):
    return np.array([X[0, 0].real, X[1, 1].real, X[2, 2].real, X[0, 1].real, X[0, 2].real, X[1, 2].real,
                     X[0, 1].imag, X[0, 2].imag, X[1, 2].imag])


def main():
    cert_path, out_path = sys.argv[1], sys.argv[2]
    tcap = float(sys.argv[3]) if len(sys.argv) > 3 else 900
    r = 0.2
    cert = json.load(open(cert_path))
    bases, rays, basis_of = build_configuration()
    lines, inc = special_lines(rays)
    nl = len(lines)

    def ray_id(v):
        return [s for s, a in enumerate(rays) if parallel(a, v)][0]

    tab = [[ray_id(tuple(e_check(from_ab(z)) for z in rr)) for rr in B] for B in cert['ray_table']]
    words = [[tab[x][int(o)] for x, o in enumerate(w)] for w, _ in cert['weighted_words']]
    wts = [int(wt) for _, wt in cert['weighted_words']]
    nw = len(words)
    # cuts as linear functionals on hvec(G)
    cutrows = []
    for c in cert['cuts']:
        H = np.array([[to_c(e_check(from_ab(c['H'][i][j]))) for j in range(3)] for i in range(3)])
        row = np.array([H[0, 0].real, H[1, 1].real, H[2, 2].real, 2 * H[0, 1].real, 2 * H[0, 2].real,
                        2 * H[1, 2].real, 2 * H[0, 1].imag, 2 * H[0, 2].imag, 2 * H[1, 2].imag])
        cutrows.append(row / np.abs(row).max())
    Cut = np.array(cutrows)
    Lc = [np.array([to_c(x) for x in v]) for v in lines]
    Lvec = [hvec(np.outer(v, v.conj()) / np.vdot(v, v).real) for v in Lc]
    Rc = [np.array([to_c(x) for x in a]) for a in rays]
    Rc = [a / np.linalg.norm(a) for a in Rc]
    rng = np.random.default_rng(4242)
    Pvec = []
    for a in Rc:
        U, _, _ = np.linalg.svd(np.eye(3) - np.outer(a, a.conj()))
        b1, b2 = U[:, 0], U[:, 1]
        vs = [b1, b2, (b1 + b2) / np.sqrt(2), (b1 - b2) / np.sqrt(2), (b1 + 1j * b2) / np.sqrt(2), (b1 - 1j * b2) / np.sqrt(2)]
        for _ in range(30):
            z = rng.normal(size=2) + 1j * rng.normal(size=2)
            v = z[0] * b1 + z[1] * b2
            vs.append(v / np.linalg.norm(v))
        Pvec.append([hvec(np.outer(v, v.conj())) for v in vs])
    wsc = np.array([3, 3, 3, 3 * np.sqrt(2), 3 * np.sqrt(2), 3 * np.sqrt(2), 3 * np.sqrt(2), 3 * np.sqrt(2), 3 * np.sqrt(2)])
    off = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], float)
    nsolve = [0]
    cache = {}

    def feasible(T):
        if not T:
            return True, None
        key = tuple(sorted(T))
        if key in cache:
            return cache[key]
        common = set(words[T[0]])
        for i in T[1:]:
            common &= set(words[i])
        cols = [Lvec[l] for l in range(nl) if all(inc[l] & set(words[i]) for i in T)]
        for a in common:
            cols += Pvec[a]
        if not cols:
            cache[key] = (False, None)
            return cache[key]
        A = np.array(cols).T
        c = cp.Variable(A.shape[1], nonneg=True)
        g = A @ c
        cons = [g[0] + g[1] + g[2] == 1, cp.norm(cp.multiply(wsc, g) - off, 2) <= r * (1 - 1e-7), Cut @ g >= 1e-9]
        prob = cp.Problem(cp.Minimize(0), cons)
        nsolve[0] += 1
        try:
            prob.solve(solver=cp.CLARABEL)
            ok = prob.status in ('optimal',)
        except Exception:
            ok = False
        G = None
        if ok:
            gv = A @ c.value
            # re-verify the numerical point
            rad = np.linalg.norm(wsc * gv - off)
            ok = abs(gv[:3].sum() - 1) < 1e-7 and rad <= r + 1e-7 and (Cut @ gv).min() >= -1e-7
            G = gv.tolist()
        cache[key] = (ok, G)
        return cache[key]

    order = sorted(range(nw), key=lambda i: -wts[i])
    suffix = [0] * (nw + 1)
    for k in range(nw - 1, -1, -1):
        suffix[k] = suffix[k + 1] + wts[order[k]]
    best = [0, [], None]
    nodes = [0]
    t0 = time.time()
    stopped = [False]

    def rec(start, T, val):
        nodes[0] += 1
        if val > best[0]:
            best[0], best[1] = val, list(T)
            best[2] = feasible(T)[1] if T else None
            print('best', val, sorted(T), round(time.time() - t0, 1), flush=True)
        if time.time() - t0 > tcap:
            stopped[0] = True
            return
        for k in range(start, nw):
            if val + suffix[k] <= best[0]:
                return
            T2 = T + [order[k]]
            if feasible(T2)[0]:
                rec(k + 1, T2, val + wts[order[k]])
            if stopped[0]:
                return

    rec(0, [], 0)
    out = {'method': 'B&B over weighted words, SOCP feasibility over ball(1/5) n cert cuts, inner approx of C(T)',
           'max_weight_found': best[0], 'witness_words': [cert['weighted_words'][i][0] for i in sorted(best[1])],
           'witness_G_hvec': best[2], 'nodes': nodes[0], 'socp_solves': nsolve[0],
           'complete': not stopped[0], 'time_cap_s': tcap, 'secs': round(time.time() - t0, 1),
           'cert_cap': cert['cap']}
    print(json.dumps(out), flush=True)
    json.dump(out, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
