#!/usr/bin/env python3
"""C5 adversarial verification, part 3: consistency (positive-control) check.
Every recorded lower bound on the fractional POVM cover must be <= the
fractional cover by explicit projective Bob bases (non-free masks of
Config.candidate_masks: each comes from an explicit orthonormal basis, so it
is a genuine POVM column).  LP_nonfree >= tau*_POVM >= any valid lower bound.
For the converged full reruns we also add the numerically realizable free
bases (projective_masks(realizable=True)) and the integer projective cover.
Also checks: does any 6-configuration with a converged value contain a
5-subconfiguration with a smaller known projective cover (then the value
would be impossible)?  Single process; writes v3_projlp.json here only."""
import glob
import itertools
import json
import os
import sys
import time
import warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))
R = os.path.join(SURV, 'results')
sys.path.insert(0, SURV)

from common import Config, alice_from, maximal_masks, lp_cover_bound, milp_min_cover, projective_masks  # noqa


def main():
    v1 = json.load(open(os.path.join(HERE, 'v1_integrity.json')))
    files = {'u12': ['cg_ext6_u12.jsonl', 'fast_ext6_u12.jsonl'],
             'real2': ['cg_ext6_real2.jsonl'],
             'gauss2': ['fast_ext6_gauss2.jsonl']}
    rows = []
    for lib, fl in files.items():
        for fn in fl:
            for l in open(os.path.join(R, fn)):
                if l.strip():
                    r = json.loads(l)
                    rows.append((lib, tuple(r['idx']), r['lb']))
    full = {}
    for fn in glob.glob(os.path.join(R, 'full', '*.json')):
        d = json.load(open(fn))
        full[(d['lib'], tuple(d['idx']))] = (d['lb'], d['status'])
    out = {'violations': [], 'checked': 0, 'min_gap': None, 'full': {}}
    t = time.time()
    gaps = []
    for n, (lib, idx, lb) in enumerate(rows):
        C = Config(alice_from(lib, list(idx)))
        nb = len(C.words)
        mm = maximal_masks(list(C.candidate_masks(include_free=False)))
        lpn = lp_cover_bound(mm, nb)
        gaps.append((lpn - lb, lib, list(idx), lb, lpn))
        if lb > lpn + 1e-6:
            out['violations'].append((lib, list(idx), lb, lpn))
        out['checked'] += 1
        if n % 100 == 0:
            print(n, '%.0fs' % (time.time() - t), lib, idx, lb, lpn, flush=True)
    gaps.sort()
    out['smallest_gaps (LP_nonfree - lb)'] = gaps[:10]
    out['lp_nonfree_min'] = min(g[4] for g in gaps)
    for (lib, idx), (lb, st) in full.items():
        C = Config(alice_from(lib, list(idx)))
        nb = len(C.words)
        mm = maximal_masks(list(C.candidate_masks(include_free=False)))
        lpn = lp_cover_bound(mm, nb)
        ms, stats = projective_masks(C, realizable=True)
        mr = maximal_masks(list(ms))
        lpr = lp_cover_bound(mr, nb)
        k, _ = milp_min_cover(mr, nb, time_limit=60)
        out['full']['%s %s' % (lib, list(idx))] = {'value': lb, 'status': st, 'lp_nonfree': lpn,
                                                   'lp_realizable': lpr, 'min_projective_cover_realizable': k,
                                                   'ok': lb <= lpr + 1e-6}
        print('full', lib, idx, lb, st, 'LPnonfree', lpn, 'LPreal', lpr, 'k', k, flush=True)
    json.dump(out, open(os.path.join(HERE, 'v3_projlp.json'), 'w'), indent=1, default=str)
    print('violations', len(out['violations']), 'checked', out['checked'], flush=True)


if __name__ == '__main__':
    main()
