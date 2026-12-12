#!/usr/bin/env python3
"""Evaluate Cabello-type configurations at the maximally entangled state.

For every configuration:
  * projective Bob bases with continuous orientations (search/evaluator case
    split; 'free' bases taken conservatively): LP and MILP  -> lower bounds
    on the number of projective settings;
  * column generation over ALL Bob POVMs (search/povm_check): fractional cover
    at G = I -> lower bound on the number of POVM settings (valid when the
    pricing step completed);
  * an integer cover over exact (non-free) projective masks + the POVM columns
    produced by column generation (each re-checked for cone feasibility):
    a constructive UPPER bound on the number of POVM settings;
  * words that no POVM can exclude at G = I (then no game exists at G = I).
All numerical (floating-point orthogonality, HiGHS, Clarabel SDP).
"""
import argparse
import json
import math
import os
import sys
import time
import warnings
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402


def target_for(m):
    return 44 // m          # largest Bob count with product <= 44


def to_alice(spec):
    return [[np.array([complex(*z) for z in v]) for v in B] for B in spec]


def from_alice(al):
    return [[[[float(z.real), float(z.imag)] for z in v] for v in B] for B in al]


def word_excludable(C, cone):
    """Bitmask of words excludable by some POVM at the cone's G."""
    ok = 0
    nb = len(C.words)
    for w in range(nb):
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        if cone.feasible(e):
            ok |= 1 << w
    return ok


def closure_of(cone, nb, E):
    clo = (1 << nb) - 1
    for g in range(len(cone.masks)):
        if (E >> g) & 1:
            clo &= cone.masks[g]
    return clo


def elig_of_set(cone, T_mask):
    E = (1 << len(cone.masks)) - 1
    x = T_mask
    while x:
        low = x & -x
        w = low.bit_length() - 1
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        E &= e
        x ^= low
    return E


def evaluate(job):
    warnings.filterwarnings('ignore')
    import povm_check as PC
    name, spec, opts = job
    t0 = time.time()
    rec = {'name': name}
    try:
        al = FC.distinct_bases(to_alice(spec))
        if not FC.orthonormal_ok(al):
            rec['error'] = 'not orthonormal'
            return rec
        C = FC.Config(al)
        m = C.m
        nb = len(C.words)
        tgt = target_for(m)
        rec.update({'m': m, 'target': tgt})
        ms = C.candidate_masks(include_free=True)
        rec['special_lines'] = len(C.S)
        hist = {}
        for s in C.S:
            k = len(C.incidence(s))
            hist[str(k)] = hist.get(str(k), 0) + 1
        rec['inc_hist'] = hist
        nonfree = [mk for mk, (kind, v) in ms.items() if kind != 'v']
        rec['max_mask_nonfree'] = max((FC.popcount(x) for x in nonfree), default=0)
        lp = FC.lp_cover_bound(list(ms), nb)
        rec['proj_lp_cons'] = None if lp == float('inf') else round(lp, 6)
        if lp < float('inf') and lp <= opts.get('milp_if_lp', 99):
            k, _ = FC.milp_min_cover(list(ms), nb, time_limit=opts.get('milp_time', 30))
            rec['proj_milp_cons'] = k
        lpn = FC.lp_cover_bound(nonfree, nb)
        rec['proj_lp_nonfree'] = None if lpn == float('inf') else round(lpn, 6)
        # ---- POVM column generation at G = I (or at a point of W if I is not admissible)
        cone = PC.Cone(C, None)
        exc = word_excludable(C, cone)
        rec['unexcludable_words'] = nb - FC.popcount(exc)
        G = None
        if rec['unexcludable_words'] > 0:
            import wset
            bad = [C.words[w] for w in range(nb) if not (exc >> w) & 1]
            wr = wset.max_lmin(al, words=bad)
            rec['W_sub_status'] = wr.get('status')
            if wr.get('status') in ('optimal', 'optimal_inaccurate'):
                wr = wset.max_lmin(al)
            rec['W_status'] = wr.get('status')
            if wr.get('status') not in ('optimal', 'optimal_inaccurate'):
                rec['verdict'] = 'W empty: no perfect game at any state (numerical SDP)'
                rec['time'] = round(time.time() - t0, 2)
                return rec
            rec['W_tmax'] = wr['tmax']
            rec['W_eig'] = wr['eig']
            rec['W_amp_ratio'] = wr['amp_ratio_s3_s1']
            rec['W_G'] = wr['G']
            if wr['tmax'] < 1e-6:
                rec['verdict'] = 'W contains only Schmidt-rank<=2 marginals: no game (numerical)'
                rec['time'] = round(time.time() - t0, 2)
                return rec
            G = np.array([[complex(*z) for z in row] for row in wr['G']])
            G = 3 * G / np.trace(G).real
            cone = PC.Cone(C, G)
            exc = word_excludable(C, cone)
            rec['unexcludable_at_Wpoint'] = nb - FC.popcount(exc)
            if rec['unexcludable_at_Wpoint'] > 0:
                rec['verdict'] = 'W point found but excludability re-check failed (numerical edge)'
                rec['time'] = round(time.time() - t0, 2)
                return rec
            rec['cg_state'] = 'W max-lambda_min point'
        else:
            rec['cg_state'] = 'maximally entangled'
        if opts.get('cg', True):
            t1 = time.time()
            try:
                tstar, done, cols = PC.column_generation(al, G=G, verbose=False,
                                                         node_limit=opts.get('node_limit', 300_000),
                                                         max_iter=opts.get('max_iter', 200), return_cols=True)
                rec['povm_lp'] = round(tstar, 6)
                rec['povm_lp_complete'] = bool(done)
            except Exception as e:
                rec['povm_lp'] = None
                rec['povm_lp_complete'] = False
                rec['cg_error'] = repr(e)
                cols = []
            rec['cg_time'] = round(time.time() - t1, 2)
            good = []
            for c in cols:
                if FC.popcount(c) <= 1:
                    good.append(c)
                    continue
                E = elig_of_set(cone, c)
                if cone.feasible(E):
                    good.append(closure_of(cone, nb, E))
            pool = FC.maximal_masks(nonfree + good) if G is None else FC.maximal_masks(good)
            rec['n_povm_cols'] = len(good)
            k_up, sol = FC.milp_min_cover(pool, nb, time_limit=opts.get('milp_time', 30))
            rec['povm_int_upper'] = k_up
            if sol is not None:
                rec['povm_int_sizes'] = sorted((FC.popcount(x) for x in sol), reverse=True)
            if rec.get('povm_lp') is not None:
                lb = math.ceil(rec['povm_lp'] - 1e-6) if done else None
                rec['povm_lower'] = lb
                rec['promising'] = bool((lb is not None and lb <= tgt) or (not done) or (k_up is not None and k_up <= tgt))
        rec['time'] = round(time.time() - t0, 2)
    except Exception as e:
        import traceback
        rec['error'] = repr(e) + traceback.format_exc()[-800:]
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('configs', help='JSON list of {name, alice}')
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--node-limit', type=int, default=300_000)
    ap.add_argument('--milp-if-lp', type=float, default=99)
    ap.add_argument('--no-cg', action='store_true')
    args = ap.parse_args()
    cfgs = json.load(open(args.configs))
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            try:
                done.add(json.loads(line)['name'])
            except Exception:
                pass
    opts = {'node_limit': args.node_limit, 'milp_if_lp': args.milp_if_lp, 'cg': not args.no_cg}
    jobs = [(c['name'], c['alice'], opts) for c in cfgs if c['name'] not in done]
    print('configs', len(cfgs), 'todo', len(jobs), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs) as P:
        for i, rec in enumerate(P.imap_unordered(evaluate, jobs, chunksize=1)):
            f.write(json.dumps(rec) + '\n')
            f.flush()
            flag = ''
            if rec.get('promising'):
                flag = 'PROMISING'
            print(i, '%.0fs' % (time.time() - t), rec.get('name'), 'm', rec.get('m'), 'tgt', rec.get('target'),
                  'projLP', rec.get('proj_lp_cons'), 'povmLP', rec.get('povm_lp'), rec.get('povm_lp_complete'),
                  'up', rec.get('povm_int_upper'), 'unexc', rec.get('unexcludable_words'),
                  rec.get('error', '')[:200], flag, flush=True)


if __name__ == '__main__':
    main()
