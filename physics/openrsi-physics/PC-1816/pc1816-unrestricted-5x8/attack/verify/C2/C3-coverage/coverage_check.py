#!/usr/bin/env python3
"""Coverage audit for claim C3 (track C2, 5x8 at G = I).
Reconstructs the claimed family (all E57 and real2 five-basis orbits, all
gauss2 and u12 near-misses) from search/results, and checks that
  (i)  jobs_5x8_cg.json  = family minus earlier near-miss results (+ the
       earlier node-limit failures),
  (ii) fast_5x8(.jsonl, _rev) cover every job without error, all bounds > 8,
  (iii) the set of 'dead' jobs equals the set with exact certificates,
  (iv) the earlier 1,642 near-miss results (search/results/povm_cg_part*.jsonl)
       all have a converged fractional POVM value > 8 and no error/flag,
  (v)  union covers the family; reports anything missing."""
import json
import os
from collections import Counter, defaultdict

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SR = os.path.join(ROOT, 'search', 'results')
CR = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')
EPS = 1e-6


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    rep = {}
    reps = {lib: [tuple(x) for x in json.load(open(os.path.join(SR, 'reps_%s.json' % lib)))]
            for lib in ('e57', 'real2')}
    orbits = {lib: json.load(open(os.path.join(SR, 'orbits_%s.json' % lib))) for lib in ('e57', 'real2', 'gauss2', 'u12')}
    near = {lib: [tuple(x[0]) for x in orbits[lib]['near']] for lib in orbits}
    for lib in orbits:
        assert len(set(near[lib])) == len(near[lib]), 'dup near ' + lib
    rep['orbit_counts'] = {lib: orbits[lib]['orbits'] for lib in orbits}
    rep['reps_len'] = {lib: len(reps[lib]) for lib in reps}
    rep['reps_unique'] = {lib: len(set(reps[lib])) for lib in reps}
    rep['near_counts'] = {lib: len(near[lib]) for lib in near}
    rep['near_lp_max'] = {lib: max(x[1] for x in orbits[lib]['near']) for lib in orbits}
    # near-misses must be orbit reps (for e57/real2)
    rep['near_subset_of_reps'] = {lib: all(n in set(reps[lib]) for n in near[lib]) for lib in reps}
    family = set()
    for lib in ('e57', 'real2'):
        family |= {(lib, r) for r in reps[lib]}
    for lib in ('gauss2', 'u12'):
        family |= {(lib, r) for r in near[lib]}
    rep['family_size'] = len(family)
    rep['family_by_lib'] = dict(Counter(l for l, _ in family))

    # earlier results
    early = {}
    early_bad = []
    for fn in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        for r in jl(os.path.join(SR, fn)):
            lib, idx, val, heavy, dt, err = r
            key = (lib, tuple(idx))
            if key in early:
                early_bad.append(('duplicate', key))
            early[key] = (val, heavy, err)
            if err is not None or heavy is not False or val is None or not val > 8 + EPS:
                early_bad.append((key, val, heavy, err))
    rep['earlier_records'] = len(early)
    rep['earlier_by_lib'] = dict(Counter(k[0] for k in early))
    rep['earlier_bad_or_flagged'] = early_bad[:20]
    rep['earlier_min_value'] = min(v[0] for v in early.values() if v[0] is not None)
    rep['earlier_value_hist_low'] = sorted(Counter(round(v[0], 3) for v in early.values() if v[0] is not None).items())[:8]
    rep['earlier_not_in_family'] = [k for k in early if k not in family][:10]
    unfinished = [('real2', tuple(x[0])) for x in json.load(open(os.path.join(SR, 'povm_cg_unfinished.json')))]
    rep['unfinished'] = unfinished
    rep['unfinished_in_earlier'] = [k in early for k in unfinished]
    # near-misses not in earlier results
    near_missing_early = {lib: [n for n in near[lib] if (lib, n) not in early] for lib in near}
    rep['near_without_earlier_result'] = {lib: len(v) for lib, v in near_missing_early.items()}

    # jobs
    J = [(l, tuple(i)) for l, i in json.load(open(os.path.join(CR, 'jobs_5x8_cg.json')))]
    rep['jobs'] = len(J)
    rep['jobs_unique'] = len(set(J))
    rep['jobs_by_lib'] = dict(Counter(l for l, _ in J))
    rep['jobs_not_in_family'] = [k for k in J if k not in family][:10]
    rep['jobs_overlapping_earlier'] = [k for k in J if k in early][:10]
    expected_jobs = family - set(early.keys())
    rep['expected_jobs (family minus earlier)'] = len(expected_jobs)
    rep['expected_jobs_missing_from_jobs'] = sorted(expected_jobs - set(J))[:20]
    rep['n_expected_jobs_missing_from_jobs'] = len(expected_jobs - set(J))
    rep['jobs_minus_expected'] = sorted(set(J) - expected_jobs)[:20]

    # fast results
    best = {}
    per = defaultdict(list)
    errs = []
    for fn in ('fast_5x8.jsonl', 'fast_5x8_rev.jsonl'):
        for r in jl(os.path.join(CR, fn)):
            key = (r['lib'], tuple(r['idx']))
            if r.get('err'):
                errs.append((fn, key, r['err'][:100]))
                continue
            per[key].append((fn, r.get('lb'), r.get('method'), r.get('unexcludable_words')))
            if key not in best or r['lb'] > best[key]:
                best[key] = r['lb']
    rep['fast_records_errors'] = errs[:5]
    rep['fast_configs_with_result'] = len(best)
    rep['fast_configs_not_in_jobs'] = [k for k in best if k not in set(J)][:5]
    rep['jobs_without_fast_result'] = [k for k in J if k not in best][:10]
    incons = [(k, v) for k, v in per.items() if len(v) > 1 and len({x[1] >= 1e8 for x in v}) > 1]
    rep['overlap_records'] = sum(1 for v in per.values() if len(v) > 1)
    rep['overlap_dead_vs_bound_inconsistent'] = incons[:5]
    rep['jobs_bound_le_8'] = [(k, best[k]) for k in J if k in best and not best[k] > 8 + EPS]
    dead = {k for k, v in best.items() if v >= 1e8}
    bounded = {k: v for k, v in best.items() if v < 1e8}
    rep['dead_jobs'] = len(dead)
    rep['bounded_jobs'] = sorted(((k[0], list(k[1]), v) for k, v in bounded.items()), key=lambda t: t[2])
    # exact certificates
    ed = jl(os.path.join(CR, 'exact_dead5.jsonl'))
    cert = {(r['lib'], tuple(r['idx'])) for r in ed if r.get('certified_word')}
    rep['exact_certified'] = len(cert)
    rep['dead_without_cert'] = sorted(dead - cert)[:10]
    rep['cert_not_dead_in_fast'] = sorted(cert - dead)[:10]
    rep['cert_not_in_jobs'] = sorted(cert - set(J))[:10]

    # union coverage of the family
    covered = set(early) | set(best)
    miss = sorted(family - covered)
    rep['family_missing_from_union'] = miss[:20]
    rep['n_family_missing_from_union'] = len(miss)
    # all members of the family excluded for 5x8?
    not_excl = []
    for k in family:
        if k in best and best[k] > 8 + EPS:
            continue
        if k in early and early[k][0] is not None and early[k][0] > 8 + EPS and early[k][2] is None and early[k][1] is False:
            continue
        not_excl.append(k)
    rep['family_not_excluded'] = sorted(not_excl)[:20]
    rep['n_family_not_excluded'] = len(not_excl)
    print(json.dumps(rep, indent=1, default=str))
    json.dump(rep, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'coverage_check_out.json'), 'w'),
              indent=1, default=str)


if __name__ == '__main__':
    main()
