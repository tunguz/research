#!/usr/bin/env python3
"""Positive controls for the independent exact pipeline (check_lower / check_upper):
run the same exact lower-bound test (all inclusion-minimal heavy closed sets
infeasible, exact separators in Q(w)) and exact upper-bound test (rational
rank-one POVM per cover column, union = all words) on a dual vector and an
integer cover produced by column generation for a KNOWN configuration:
  cabello : Cabello's 5 bases (expected 9 at G = I)
  m7      : std + diag(1,1,z6^b) F, b = 0..5 (expected 7 at G = I)
Usage: exact_check_generic.py cabello|m7 RESULT_JSON CFG_JSON CFG_NAME [procs]
Writes generic_<which>.json.
"""
import json
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_model as EM  # noqa: E402
import check_lower as CL  # noqa: E402
import check_upper as CU  # noqa: E402


def cabello_bases():
    one, w, w2 = (1, 0), (0, 1), (-1, -1)
    F = [(one, w, w2), (one, one, one), (w2, w, one)]

    def flip(v, k):
        return tuple((-z[0], -z[1]) if i == k else z for i, z in enumerate(v))
    std = [tuple(one if i == k else (0, 0) for i in range(3)) for k in range(3)]
    return [std, F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]


def model_for(which):
    if which == 'cabello':
        return EM.Model(cabello_bases())
    if which == 'm7':
        return EM.Model(EM.build_config([(0, 0, b) for b in range(6)]))
    raise ValueError(which)


WHICH = None


def init(which):
    global WHICH
    WHICH = which
    CL.MO = model_for(which)


def main():
    which, resf, cfgf, cname = sys.argv[1:5]
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    init(which)
    Mo = CL.MO
    t0 = time.time()
    out = {'which': which, 'result_file': resf}
    # rays vs the configuration actually used by the column generation
    spec = {c['name']: c for c in json.load(open(cfgf))}[cname]['alice']
    dev = 0.0
    for x in range(Mo.m):
        for o in range(3):
            v = np.array([complex(*z) for z in spec[x][o]])
            u = EM.vc(Mo.bases[x][o])
            dev = max(dev, 1 - abs(np.vdot(u / np.linalg.norm(u), v / np.linalg.norm(v))))
    out['ray_match_dev'] = dev
    out['rays_distinct'] = Mo.distinct
    out['n_lines'] = len(Mo.lines)
    res = json.load(open(resf))
    out['cg_reported'] = {k: res.get(k) for k in ('lp', 'complete', 'best_lb', 'int_upper', 'int_sizes', 'iters')}
    mu = np.array(res['best_mu'])
    fr = [Fr(float(x)).limit_denominator(2000) for x in mu]
    D = 1
    for f in fr:
        D = D * f.denominator // np.gcd(D, f.denominator)
    k = np.array([int(f * D) for f in fr])
    out['dual_denominator'] = int(D)
    out['dual_max_dev'] = float(np.max(np.abs(mu * D - k)))
    out['dual_support'] = int((k > 0).sum())
    out['dual_sum'] = str(Fr(int(k.sum()), int(D)))
    seen, minimal, expand, weight, gens = CL.heavy_closed_sets(k, D)
    out['heavy_closed_sets'] = len(seen)
    out['minimal_heavy'] = len(minimal)
    jobs = [(i, expand(m)) for i, m in enumerate(sorted(minimal))]
    if procs > 1:
        with Pool(procs, initializer=init, initargs=(which,)) as pool:
            recs = list(pool.imap_unordered(CL.certify, jobs, chunksize=8))
    else:
        recs = [CL.certify(j) for j in jobs]
    verdicts = {}
    for r in recs:
        verdicts[r['verdict']] = verdicts.get(r['verdict'], 0) + 1
    out['minimal_verdicts'] = verdicts
    out['lower_bound_exact'] = (verdicts.get('infeasible', 0) == len(recs))
    out['lower_bound_value'] = out['dual_sum'] if out['lower_bound_exact'] else None
    # upper bound: cover columns
    cover = [int(h, 16) for h in res['int_cover_hex']]
    ALL = (1 << Mo.nw) - 1
    uni = 0
    for c in cover:
        uni |= c
    out['cover_size'] = len(cover)
    out['cover_union_all'] = uni == ALL
    from scipy.optimize import linprog
    nexact = 0
    for ci, col in enumerate(cover):
        if CL.exact_feasible_lp(col):
            nexact += 1
    out['cover_columns_exact_povm'] = nexact
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(HERE, 'generic_%s.json' % which), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
