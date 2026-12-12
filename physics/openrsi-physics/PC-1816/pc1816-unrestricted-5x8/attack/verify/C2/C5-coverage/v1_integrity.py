#!/usr/bin/env python3
"""C5 adversarial verification, part 1: coverage / integrity of the
sixth-basis extension families (u12, real2, gauss2).

Read-only with respect to track C2: imports its modules and reads its result
files; writes only into this folder (v1_integrity.json).

Checks
 1. recompute the canonical extension lists from the recorded parent lists
    (same canonicalization code as ext_six.py) and compare with
    results/ext6_<lib>_list.json;
 2. the recorded parents vs the library's near-miss list (search/results/
    orbits_<lib>.json) and vs the earlier 5-basis fractional POVM covers
    (search/results/povm_cg_part*.jsonl): how were parents selected?
 3. job lists == canonical lists; ext6 projective records have no errors;
 4. every canonical configuration has an error-free record in the files the
    claim cites with lb > 7 + 1e-6; method / status distribution; duplicate
    or foreign records;
 5. full reruns: status, lb vs lp_upper; which early-stopped bounds they had.
"""
import glob
import json
import os
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))
R = os.path.join(SURV, 'results')
sys.path.insert(0, SURV)

from common import LS, OS, SEARCH   # noqa: E402
from ext_six import canonical_many  # noqa: E402

EPS = 1e-6


def jl(fn):
    p = os.path.join(R, fn)
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.exists(p) else []


def main():
    out = {}
    # earlier 5-basis fractional POVM covers
    prev = {}
    for fn in glob.glob(os.path.join(SEARCH, 'results', 'povm_cg_part*.jsonl')):
        for l in open(fn):
            if l.strip():
                r = json.loads(l)
                prev[(r[0], tuple(r[1]))] = r[2]
    files = {'u12': ['cg_ext6_u12.jsonl', 'fast_ext6_u12.jsonl'],
             'real2': ['cg_ext6_real2.jsonl'],
             'gauss2': ['fast_ext6_gauss2.jsonl', 'cg_ext6_gauss2.jsonl']}
    for lib in ('u12', 'real2', 'gauss2'):
        o = {}
        L = json.load(open(os.path.join(R, 'ext6_%s_list.json' % lib)))
        LS.init(lib)
        perms = OS.group_perms(LS.RAYS, LS.BASES, OS.ROOTS[lib])
        o['group_order'] = int(len(perms))
        o['n_bases'] = len(LS.BASES)
        # sanity: every perm maps bases to bases bijectively
        o['perms_are_bijections'] = bool(all(len(set(p.tolist())) == len(LS.BASES) for p in perms))
        parents = [tuple(p) for p in L['near']]
        combos = sorted({tuple(sorted(A + (b,))) for A in parents for b in range(len(LS.BASES)) if b not in A})
        canon = set()
        for i in range(0, len(combos), 2000):
            canon.update(canonical_many(combos[i:i + 2000], perms))
        rec_canon = {tuple(c) for c in L['canonical']}
        o['parents_recorded'] = len(parents)
        o['n_ext_recomputed'] = len(combos)
        o['n_ext_recorded'] = L['n_ext']
        o['canonical_recomputed'] = len(canon)
        o['canonical_recorded'] = len(rec_canon)
        o['canonical_sets_equal'] = canon == rec_canon
        # parents vs near list
        near = json.load(open(os.path.join(SEARCH, 'results', 'orbits_%s.json' % lib)))['near']
        near_set = {tuple(i) for i, lp, k in near}
        o['near_list_size (lp_cons<=12.5)'] = len(near_set)
        o['parents_in_near_list'] = sum(1 for p in parents if p in near_set)
        # parents vs previous 5-basis POVM values
        pv = sorted((v, k[1]) for k, v in prev.items() if k[0] == lib)
        o['prev_5basis_povm_records'] = len(pv)
        par_vals = sorted(prev.get((lib, p)) for p in parents if (lib, p) in prev)
        o['parents_with_prev_value'] = len(par_vals)
        if par_vals:
            cut = max(par_vals)
            o['parent_prev_value_range'] = [min(par_vals), cut]
            o['nonparents_with_prev_value_<=_max_parent_value'] = [
                (list(i), v) for v, i in pv if v <= cut + 1e-9 and tuple(i) not in set(parents)][:20]
            o['count_nonparents_<=_max_parent_value'] = sum(
                1 for v, i in pv if v <= cut + 1e-9 and tuple(i) not in set(parents))
            o['prev_value_hist_all'] = dict(sorted(Counter(round(v, 3) for v, i in pv).items())[:12])
        # job list
        J = json.load(open(os.path.join(R, 'jobs_cg_ext6_%s.json' % lib)))
        jset = {tuple(i) for l, i in J}
        o['jobs'] = len(J)
        o['jobs_equal_canonical'] = jset == rec_canon
        proj = jl('ext6_%s.jsonl' % lib)
        o['projective_records'] = len(proj)
        o['projective_errors'] = sum(1 for r in proj if r.get('err'))
        o['projective_lp_cons_min'] = min(r['lp_cons'] for r in proj if 'lp_cons' in r)
        # results
        best = {}
        nrec = Counter()
        foreign = []
        errs = []
        meth = Counter()
        for fn in files[lib]:
            for r in jl(fn):
                key = tuple(r['idx'])
                nrec[fn] += 1
                if r['lib'] != lib or key not in rec_canon:
                    foreign.append((fn, r['lib'], r['idx']))
                    continue
                if r.get('err'):
                    errs.append((fn, r['idx'], str(r['err'])[:100]))
                    continue
                lb = r.get('lb', 0.0)
                m = r.get('status', r.get('method'))
                if key not in best or lb > best[key][0]:
                    best[key] = (lb, fn, m)
        o['records_per_file'] = dict(nrec)
        o['foreign_records'] = foreign[:10]
        o['n_foreign'] = len(foreign)
        o['errors'] = errs[:10]
        o['missing_canonical'] = [list(k) for k in rec_canon if k not in best][:20]
        o['n_missing'] = sum(1 for k in rec_canon if k not in best)
        o['n_lb_le_7'] = sum(1 for k, v in best.items() if v[0] <= 7 + EPS)
        o['lb_min'] = min(v[0] for v in best.values())
        o['method_hist'] = dict(Counter(v[2] for v in best.values()))
        o['smallest'] = sorted([(round(v[0], 5), list(k), v[1], v[2]) for k, v in best.items()])[:10]
        o['best_lb'] = {','.join(map(str, k)): v[0] for k, v in best.items()}
        out[lib] = o
        print(lib, json.dumps({k: v for k, v in o.items() if k not in ('best_lb',)}, default=str)[:3000], flush=True)
    # full reruns
    fr = {}
    for fn in sorted(glob.glob(os.path.join(R, 'full', '*.json'))):
        d = json.load(open(fn))
        key = '%s %s' % (d['lib'], d['idx'])
        lib = d['lib']
        es = out.get(lib, {}).get('best_lb', {}).get(','.join(map(str, d['idx'])))
        fr[key] = {'status': d['status'], 'lb': d['lb'], 'lp_upper': d.get('lp_upper'),
                   'iters': d.get('iters'), 'time': d.get('time'), 'early_stopped_lb': es,
                   'in_canonical_family': es is not None}
    out['full_reruns'] = fr
    print(json.dumps(fr, indent=1))
    pu = os.path.join(R, 'full_partial_u12_stopped.json')
    out['u12_partial'] = json.load(open(pu)) if os.path.exists(pu) else None
    for lib in ('u12', 'real2', 'gauss2'):
        out[lib].pop('best_lb', None)
    json.dump(out, open(os.path.join(HERE, 'v1_integrity.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
