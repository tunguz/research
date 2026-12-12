#!/usr/bin/env python3
"""Track F3, task 1 (and generic): symmetric column generation over ALL Bob
POVMs at a fixed G (default G = I, the maximally entangled state), with Farley
lower bounds sum(mu)/max(1,U) that are valid at every iteration.

Adapted from attack/povm/families/cg_sym.py (same pricing, same cone test),
with: output in this folder, column checkpoints (resume), the dual vector of
the best Farley iteration saved, optional symmetrisation of the duals, and an
integer cover (HiGHS MILP) over the generated columns at the end.

Label: numerical (Clarabel SDP for cone feasibility, HiGHS LP/MILP).

Usage: t1_cgsym.py CFGFILE NAME [--minutes M] [--budget B] [--G g0,g1,g2]
"""
import argparse
import json
import os
import sys
import time
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family/lib'
sys.path.insert(0, LIB)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402
import cg_sym as CS  # noqa: E402

warnings.filterwarnings('ignore')


def tag_of(nm, G):
    t = nm.replace(':', '_').replace('|', '-')
    if G is not None:
        t += '_G' + G.replace(',', '-')
    return t


def main():
    import povm_check as PC
    ap = argparse.ArgumentParser()
    ap.add_argument('cfgfile')
    ap.add_argument('name')
    ap.add_argument('--minutes', type=float, default=60)
    ap.add_argument('--budget', type=int, default=5000)
    ap.add_argument('--G', default=None, help='diagonal of G (any normalisation)')
    ap.add_argument('--symmu', action='store_true', help='average the duals over the symmetry group')
    ap.add_argument('--seedcols', default=None, help='JSON file with a list of hex masks to seed the pool (re-checked)')
    args = ap.parse_args()
    cfgs = {c['name']: c for c in json.load(open(args.cfgfile))}
    nm = args.name
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al)
    nb = len(C.words)
    G = None
    if args.G is not None:
        G = np.diag([float(x) for x in args.G.split(',')]).astype(complex)
        G = 3 * G / np.trace(G).real
    t0 = time.time()
    perms = CS.symmetry_word_perms(C, G)
    tag = tag_of(nm, args.G)
    logp = os.path.join(HERE, 'logs', 't1cg_%s.log' % tag)
    ckp = os.path.join(HERE, 'data', 't1cg_%s_cols.json' % tag)
    outp = os.path.join(HERE, 'data', 't1cg_%s.json' % tag)
    log = open(logp, 'a')
    print(json.dumps({'start': time.ctime(), 'name': nm, 'G': args.G, 'symmetries': len(perms), 'words': nb,
                      'budget': args.budget, 'minutes': args.minutes}), file=log, flush=True)
    cone = PC.Cone(C, G)
    if G is not None:
        exc = RE.word_excludable(C, cone)
        unexc = nb - FC.popcount(exc)
        print(json.dumps({'unexcludable_at_G': unexc}), file=log, flush=True)
        if unexc:
            json.dump({'name': nm, 'G_diag': args.G, 'verdict': 'some word not excludable at this G',
                       'unexcludable': unexc}, open(outp, 'w'), indent=1)
            return
    base = (list(C.candidate_masks(include_free=False)) if G is None else []) + [1 << i for i in range(nb)]
    if os.path.exists(ckp):
        base += [int(h, 16) for h in json.load(open(ckp))]
    if args.seedcols:
        for h in json.load(open(args.seedcols)):
            c = int(h, 16)
            E = RE.elig_of_set(cone, c)
            if cone.feasible(E):
                base.append(RE.closure_of(cone, nb, E))
    cols = FC.maximal_masks(base)
    cols = FC.maximal_masks(cols + [CS.apply_perm(c, wp) for c in cols for wp in perms])
    best_lb, best_mu, best_U = 0.0, None, None
    res = None
    it = -1
    for it in range(100000):
        val, mu = PC.lp_dual(cols, nb)
        if args.symmu and perms:
            acc = np.zeros(nb)
            for wp in perms:
                acc[np.array(wp)] += mu
            mu = acc / len(perms)
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, args.budget)
        lb = float(mu.sum() / max(1.0, U))
        if lb > best_lb:
            best_lb, best_mu, best_U = lb, mu.copy(), float(U)
        rec = {'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U),
               'exact': exact, 'nodes': nodes, 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols),
               'sdps': len(cone.cache), 'time': round(time.time() - t0, 1)}
        print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            res = {'lp': float(val), 'complete': True, 'best_lb': max(best_lb, float(val))}
            break
        if bestT is not None and best > 1 + 1e-7:
            c = RE.closure_of(cone, nb, bestT[1])
            cols = FC.maximal_masks(cols + [CS.apply_perm(c, wp) for wp in perms] + [c])
            json.dump([hex(x) for x in cols if FC.popcount(x) > 1], open(ckp, 'w'))
        if time.time() - t0 > args.minutes * 60:
            res = {'lp_restricted': float(val), 'complete': False, 'best_lb': best_lb}
            break
    k, sol = FC.milp_min_cover(cols, nb, time_limit=180)
    res.update({'G_diag': args.G, 'name': nm, 'm': C.m, 'target': RE.target_for(C.m), 'symmetries': len(perms),
                'iters': it + 1, 'ncols': len(cols), 'int_upper': k,
                'int_sizes': None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True),
                'int_cover_hex': None if sol is None else [hex(x) for x in sol],
                'best_farley_U': best_U, 'symmu': bool(args.symmu), 'budget': args.budget,
                'time': round(time.time() - t0, 1),
                'label': 'numerical (Clarabel SDP cone tests, HiGHS LP/MILP)'})
    if best_mu is not None:
        res['best_mu'] = [float(x) for x in best_mu]
    json.dump(res, open(outp, 'w'), indent=1)
    print(json.dumps({k_: v for k_, v in res.items() if k_ not in ('best_mu', 'int_cover_hex')}), file=log, flush=True)


if __name__ == '__main__':
    main()
