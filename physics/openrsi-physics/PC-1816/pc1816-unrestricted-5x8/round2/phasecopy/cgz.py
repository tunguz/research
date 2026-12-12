#!/usr/bin/env python3
"""Fractional cover number over ALL Bob POVMs at a fixed marginal G for one
Z6c configuration: symmetrised column generation (as families/cg_sym.py) with
best-first pricing and Farley bounds (families/cg_farley.py), on the direct
Clarabel cone (fastcone.FastCone, with a distance slack eps so that only sets
at distance > eps from the cone count as infeasible: conservative for lower
bounds).

Valid lower bound at every iteration: sum(mu) / max(1, U), U = upper bound on
max_T mu(T) over POVM-feasible word sets T from the (possibly truncated)
best-first branch and bound.  Numerical (Clarabel SOCP, HiGHS LP).
Usage: cgz.py SEED A B [--G g.json] [--minutes M] [--budget N] [--tag T]
Writes data/cg_<tag>.json (checkpointed every iteration).
"""
import argparse
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import fastcone as FCN  # noqa: E402
from evaluator import Config  # noqa: E402
from cover import maximal_masks, popcount, milp_min_cover  # noqa: E402
import povm_check as PC  # noqa: E402
import cg_sym as CS  # noqa: E402
import cg_farley as CF  # noqa: E402
import run_eval as RE  # noqa: E402


def load_G(path):
    if path is None:
        return None
    g = json.load(open(path))
    G = np.array([[complex(*z) for z in row] for row in g])
    G = (G + G.conj().T) / 2
    return 3 * G / np.trace(G).real


def run(al, G=None, minutes=20, budget=5000, log=None, outp=None, meta=None, init_cols=None, eps=1e-7):
    C = Config(al)
    nb = len(C.words)
    t0 = time.time()
    perms = CS.symmetry_word_perms(C, G)
    cone = FCN.FastCone(C, G)
    if eps:
        cone = SlackCone(C, G, eps)
    bad = FCN.unexcludable_words(C, cone)
    res = dict(meta or {})
    res.update({'m': C.m, 'words': nb, 'symmetries': len(perms), 'unexcludable': len(bad),
                'G': None if G is None else [[[float(z.real), float(z.imag)] for z in row] for row in G]})
    if bad:
        res['verdict'] = 'some word not excludable at this G'
        if outp:
            json.dump(res, open(outp, 'w'), indent=1)
        return res
    base = (list(C.candidate_masks(include_free=False)) if G is None else []) + [1 << i for i in range(nb)]
    cols = maximal_masks(base + list(init_cols or []))
    best_lb = 0.0
    hist = []
    it = 0
    complete = False
    while True:
        val, mu = PC.lp_dual(cols, nb)
        # symmetrise the dual (still dual-feasible: the column set is invariant)
        if perms and len(perms) > 1:
            ms = np.zeros(nb)
            for wp in perms:
                ms[np.array(wp)] += mu
            mu_s = ms / len(perms)
        else:
            mu_s = mu
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu_s, cone, budget)
        lb = float(mu_s.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U),
               'exact_pricing': bool(exact), 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols),
               'nodes': nodes, 'sdps': len(cone.cache), 'unknown_status': cone.n_unknown, 'time': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, float(val))
        elif bestT is not None and best > 1 + 1e-7:
            c = RE.closure_of(cone, nb, bestT[1])
            cols = maximal_masks(cols + [CS.apply_perm(c, wp) for wp in perms] + [c])
        elif bestT is None or best <= 1 + 1e-7:
            # truncated pricing found nothing heavier than 1: try the raw dual
            best2, bestT2, U2, n2, ex2 = CF.price_best_first(C, mu, cone, budget)
            lb2 = float(mu.sum() / max(1.0, U2))
            best_lb = max(best_lb, lb2)
            if bestT2 is not None and best2 > 1 + 1e-7:
                c = RE.closure_of(cone, nb, bestT2[1])
                cols = maximal_masks(cols + [CS.apply_perm(c, wp) for wp in perms] + [c])
            elif ex2 and best2 <= 1 + 1e-7:
                complete = True
                best_lb = max(best_lb, float(val))
        res.update({'iters': it + 1, 'restricted_lp': float(val), 'best_lb': best_lb, 'complete': complete,
                    'time': round(time.time() - t0, 1), 'hist': hist[-50:], 'final_mu': [float(x) for x in mu_s]})
        if outp and (it % 5 == 0 or complete):
            json.dump(res, open(outp, 'w'))
        it += 1
        if complete or time.time() - t0 > minutes * 60:
            break
    k, sol = milp_min_cover(cols, nb, time_limit=120)
    res['int_upper_restricted'] = k
    res['int_sizes'] = None if sol is None else sorted((popcount(x) for x in sol), reverse=True)
    res['cover_masks'] = None if sol is None else [hex(x) for x in sol]
    res['ncols'] = len(cols)
    res['cols'] = [hex(x) for x in cols]
    if outp:
        json.dump(res, open(outp, 'w'))
    return res


class SlackCone(FCN.FastCone):
    """feasible(E) <=> dist(G, C(E)) <= eps (Frobenius, on the 9 real coords)."""

    def __init__(self, C, G, eps):
        super().__init__(C, G)
        self.eps = eps

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            self.cache[E] = False
            return False
        ok, unk = slack_member(self.G, [self.lines[g] for g in Ls], [self.planes[p] for p in Ps], self.eps)
        if unk:
            self.n_unknown += 1
        self.cache[E] = ok
        return ok


def slack_member(G, line_vecs, plane_Us, eps):
    import clarabel
    import scipy.sparse as sp
    nL, nP = len(line_vecs), len(plane_Us)
    n = nL + 4 * nP + 9            # + residual r (9 real coords)
    cols = []
    for v in line_vecs:
        cols.append(FCN.herm_vec(np.outer(v, np.conj(v)))[:, None])
    for U in plane_Us:
        cols.append(FCN.plane_cols(U))
    cols.append(np.eye(9))
    Aeq = np.hstack(cols)
    blocks = [sp.csc_matrix(Aeq)]
    b = [FCN.herm_vec(G)]
    cones = [clarabel.ZeroConeT(9)]
    if nL:
        blk = sp.hstack([-sp.identity(nL), sp.csc_matrix((nL, n - nL))])
        blocks.append(blk)
        b.append(np.zeros(nL))
        cones.append(clarabel.NonnegativeConeT(nL))
    T = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], dtype=float)
    for p in range(nP):
        row = sp.lil_matrix((4, n))
        row[:, nL + 4 * p: nL + 4 * p + 4] = -T
        blocks.append(row.tocsc())
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    # ||r|| <= eps  (off-diagonal coordinates weighted sqrt2 -> Frobenius)
    W = np.diag([1, 1, 1] + [np.sqrt(2)] * 6)
    row = sp.lil_matrix((10, n))
    row[1:, n - 9:] = -W
    blocks.append(row.tocsc())
    bb = np.zeros(10)
    bb[0] = eps
    b.append(bb)
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.vstack(blocks).tocsc()
    st = clarabel.DefaultSettings()
    st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), np.zeros(n), A, np.concatenate(b), cones, st).solve()
    S = clarabel.SolverStatus
    if sol.status in (S.Solved, S.AlmostSolved):
        return True, False
    if sol.status == S.PrimalInfeasible:
        return False, False
    return True, True               # unknown or almost-infeasible: count as feasible


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--G')
    ap.add_argument('--minutes', type=float, default=20)
    ap.add_argument('--budget', type=int, default=5000)
    ap.add_argument('--eps', type=float, default=1e-7)
    ap.add_argument('--tag', default=None)
    ap.add_argument('--init', default=None, help='json with cols (hex) to warm start')
    args = ap.parse_args()
    seeds = CM.load_seeds()
    al = CM.distinct_bases(CM.z6c_config(CM.seed_matrix(seeds[args.seed]), args.a, args.b))
    G = load_G(args.G)
    tag = args.tag or 'eis%d_%d_Z6c_%d%d%s' % (seeds[args.seed]['k'], args.seed, args.a, args.b, '' if G is None else '_G')
    outp = os.path.join(CM.HERE, 'data', 'cg_%s.json' % tag)
    init = None
    if args.init:
        init = [int(x, 16) for x in json.load(open(args.init))['cols']]
    with open(os.path.join(CM.HERE, 'logs', 'cg_%s.log' % tag), 'w') as log:
        res = run(al, G, args.minutes, args.budget, log, outp,
                  meta={'name': 'eis%d_%d:Z6c_%d%d' % (seeds[args.seed]['k'], args.seed, args.a, args.b),
                        'G_file': args.G, 'budget': args.budget, 'eps': args.eps}, init_cols=init, eps=args.eps)
    print(json.dumps({k: v for k, v in res.items() if k not in ('hist', 'final_mu', 'cols', 'cover_masks')}))


if __name__ == '__main__':
    main()
