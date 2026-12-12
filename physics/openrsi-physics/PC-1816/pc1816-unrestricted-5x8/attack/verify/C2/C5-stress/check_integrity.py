#!/usr/bin/env python3
"""C5 stress test, step 1: integrity of the recorded evidence.

For each library (u12, real2, gauss2): the canonical extension list
(results/ext6_<lib>_list.json), the projective evaluation file
(results/ext6_<lib>.jsonl, which make_jobs.py filters to rows with lp_cons),
the CG job list, and the bound files.  Checks that every canonical
configuration has an error-free record with lb > 7 + 1e-6, reports the
smallest recorded bounds and any configuration missing or errored.
Read-only on the track's files."""
import json
import os
from collections import defaultdict

S = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results'
OUT = os.path.dirname(os.path.abspath(__file__))


def jl(fn):
    p = os.path.join(S, fn)
    if not os.path.exists(p):
        return []
    return [json.loads(l) for l in open(p) if l.strip()]


report = {}
for lib, bound_files in [('u12', ['cg_ext6_u12.jsonl', 'fast_ext6_u12.jsonl']),
                         ('real2', ['cg_ext6_real2.jsonl']),
                         ('gauss2', ['fast_ext6_gauss2.jsonl', 'cg_ext6_gauss2.jsonl'])]:
    L = json.load(open(os.path.join(S, 'ext6_%s_list.json' % lib)))
    canon = [tuple(c) for c in L['canonical']]
    proj = jl('ext6_%s.jsonl' % lib)
    proj_ok = {tuple(r['idx']) for r in proj if 'lp_cons' in r}
    proj_err = [r for r in proj if 'lp_cons' not in r]
    jobs = [tuple(i) for l, i in json.load(open(os.path.join(S, 'jobs_cg_ext6_%s.json' % lib)))]
    best = {}
    errs = defaultdict(list)
    recs_per = defaultdict(int)
    for fn in bound_files:
        for r in jl(fn):
            k = tuple(r['idx'])
            recs_per[k] += 1
            if r.get('err'):
                errs[k].append((fn, str(r['err'])[:120]))
                continue
            lb = r.get('lb')
            if lb is None:
                continue
            if lb > best.get(k, (-1, None))[0]:
                best[k] = (lb, fn, r.get('status', r.get('method')))
    missing = [c for c in canon if c not in best]
    low = [c for c in canon if c in best and best[c][0] <= 7 + 1e-6]
    srt = sorted((best[c][0], c, best[c][1], best[c][2]) for c in canon if c in best)
    rep = {
        'parents': len(L['near']), 'n_ext_raw': L['n_ext'], 'canonical': len(canon),
        'canonical_unique': len(set(canon)),
        'proj_rows': len(proj), 'proj_ok_unique': len(proj_ok), 'proj_err_rows': len(proj_err),
        'canon_not_in_proj_ok': [list(c) for c in canon if c not in proj_ok],
        'jobs': len(jobs), 'jobs_unique': len(set(jobs)),
        'canon_not_in_jobs': [list(c) for c in canon if c not in set(jobs)],
        'jobs_not_in_canon': [list(c) for c in set(jobs) if c not in set(canon)],
        'with_bound': sum(1 for c in canon if c in best),
        'missing_bound': [list(c) for c in missing],
        'bound_le_7': [list(c) for c in low],
        'errored_configs': {str(list(k)): v for k, v in errs.items()},
        'smallest10': [(round(a, 5), list(c), f, s) for a, c, f, s in srt[:10]],
        'largest3': [(round(a, 5), list(c), f, s) for a, c, f, s in srt[-3:]],
        'source_counts': {fn: sum(1 for c in canon if c in best and best[c][1] == fn) for fn in bound_files},
    }
    report[lib] = rep
    print(lib, {k: (v if not isinstance(v, (list, dict)) or len(v) < 12 else ('len', len(v))) for k, v in rep.items()})
    print()

json.dump(report, open(os.path.join(OUT, 'integrity.json'), 'w'), indent=1)
