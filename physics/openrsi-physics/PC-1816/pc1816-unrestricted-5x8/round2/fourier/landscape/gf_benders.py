#!/usr/bin/env python3
"""Geometry-free pricing by combinatorial Benders (lazy no-subset cuts).
max sum_w mu_w z_w  over generator sets E (y_g = [g in E]) with
z_w <= 1 - y_g for g not eligible for w   (w excluded unless E subset of elig w),
subject to: E is not a subset of any KNOWN set N that misses W_A
(cut  sum_{g not in N} y_g >= 1),  since 'meets W_A' is monotone.
Each IP optimum is an UPPER bound on max{mu(T) : cone(elig T) meets W_A}; if
the optimal E meets W_A the bound is attained.  Otherwise E is lifted to a
maximal non-meeting N and the cut (with all 72 images) is added.
Usage: gf_benders.py mu.npy tau out.json [minutes]"""
import json, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from fl_common import *


def main():
    mu = np.load(sys.argv[1]); tau = float(sys.argv[2]); out = sys.argv[3]
    minutes = float(sys.argv[4]) if len(sys.argv) > 4 else 60
    S = Setup(); sym = S.symmetries()
    gp = [s['gen_perm'] for s in sym]
    A = json.load(open('w_map.jsonl.active.json'))
    Q = [int(w) for w in np.nonzero(mu > 1e-12)[0]]
    n = len(Q); ng = S.ng
    fcI = FastCone(S, np.eye(3))
    cache = {}
    stats = {'sdp': 0, 'fast': 0}

    def wmeet(E):
        r = cache.get(E)
        if r is not None:
            return r
        if fcI.feasible(E):
            stats['fast'] += 1; cache[E] = True; return True
        gl = S.gen_list(E)
        span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            cache[E] = False; return False
        P = GProblem(S); P.add_cone(E)
        for w in A: P.add_word(w)
        st, G, obj, sol = P.solve(D=None, max_iter=400)
        stats['sdp'] += 1
        ok = ('Solved' in st)
        cache[E] = ok
        return ok

    # static rows: z_w + y_g <= 1
    rr, cc, vv, lo, hi = [], [], [], [], []
    r = 0
    for q, w in enumerate(Q):
        e = S.elig_word[w]
        for g in range(ng):
            if not (e >> g) & 1:
                rr += [r, r]; cc += [ng + q, g]; vv += [1, 1]; lo.append(-np.inf); hi.append(1); r += 1
    static = (rr, cc, vv, lo, hi, r)
    cuts = []           # list of frozenset N (non-meeting, maximal-ish)
    cutset = set()
    cobj = np.zeros(ng + n); cobj[ng:] = -mu[Q]
    integ = np.zeros(ng + n); integ[:ng] = 1
    bnds = Bounds(np.zeros(ng + n), np.ones(ng + n))
    t0 = time.time()
    hist = []
    best_feas = 0.0; bestE = None
    UB = float('inf')
    it = 0
    while True:
        it += 1
        rr, cc, vv, lo, hi, r = static
        rr = list(rr); cc = list(cc); vv = list(vv); lo = list(lo); hi = list(hi)
        for N in cuts:
            for g in range(ng):
                if g not in N:
                    rr.append(r); cc.append(g); vv.append(1)
            lo.append(1); hi.append(np.inf); r += 1
        Am = sparse.csr_matrix((vv, (rr, cc)), shape=(r, ng + n))
        res = milp(cobj, constraints=LinearConstraint(Am, lo, hi), integrality=integ, bounds=bnds,
                   options={'time_limit': 300, 'disp': False, 'mip_rel_gap': 1e-9})
        if res.x is None:
            UB = 0.0; break
        db = getattr(res, 'mip_dual_bound', None)
        UB = -db if db is not None else -res.fun
        y = res.x[:ng]
        E = 0
        for g in range(ng):
            if y[g] > 0.5:
                E |= 1 << g
        # the IP may leave unused generators at 0: E is the minimal choice; weight of T(E)
        T = S.closure(E) if E else (1 << NW) - 1
        wT = float(mu[bits_to_bool(T)].sum())
        rec = {'iter': it, 'UB': UB, 'ip_val': -res.fun, 'wT': wT, 'cuts': len(cuts), 'sdp': stats['sdp'], 't': round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        if UB < tau - 1e-9:
            break
        if E and wmeet(E):
            best_feas = max(best_feas, wT); bestE = E
            break
        # lift E to a maximal non-meeting set N
        N = E
        cutw = np.array([float((~S.mask_bool[g][Q]) @ mu[Q]) for g in range(ng)])
        order = sorted(range(ng), key=lambda g: cutw[g])     # add weight-preserving generators first
        for g in order:
            if (N >> g) & 1:
                continue
            if not wmeet(N | (1 << g)):
                N |= 1 << g
        Nset = frozenset(S.gen_list(N))
        added = 0
        for h in range(len(sym)):
            img = frozenset(gp[h][g] for g in Nset)
            if img not in cutset:
                cutset.add(img); cuts.append(img); added += 1
        if time.time() - t0 > minutes * 60:
            break
    out_rec = {'tau': tau, 'mu_total': float(mu.sum()), 'support': n, 'UB_final': UB, 'best_feasible_weight': best_feas,
               'best_feasible_gens': None if bestE is None else S.gen_list(bestE), 'iters': it, 'cuts': len(cuts),
               'stats': stats, 'time': round(time.time() - t0, 1), 'hist': hist[-20:],
               'proved_no_set_above_tau': UB < tau - 1e-9,
               'implied_uniform_lower_bound': float(mu.sum()) / max(UB, 1e-12) if UB < float('inf') else None}
    json.dump(out_rec, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out_rec.items() if k != 'hist'}), flush=True)


if __name__ == '__main__':
    main()
