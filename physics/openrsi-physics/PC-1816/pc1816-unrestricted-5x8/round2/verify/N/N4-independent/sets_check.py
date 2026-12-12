#!/usr/bin/env python3
"""Verifier N4: set identities between round one's lists and the configurations
whose W-emptiness certificate passed MY exact check (exact_check_wcerts.json).
Reads round-one files directly (not track N's jobs.json / summarize.py)."""
import json
import os
import sys
from collections import Counter

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SV = os.path.join(ROOT, 'attack/povm/survivors/results')
SR = os.path.join(ROOT, 'search/results')
HERE = os.path.dirname(os.path.abspath(__file__))


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    chk = json.load(open(os.path.join(HERE, 'exact_check_wcerts.json')))
    ok = {(r['lib'], tuple(r['idx'])) for r in chk['results'] if r['ok']}
    bad = [(r['lib'], r['idx'], r['why']) for r in chk['results'] if not r['ok']]
    out = {'n_certs_checked': chk['n'], 'n_certs_ok': len(ok), 'failed': bad,
           'ok_by_lib_m': Counter('%s/%d' % (l, len(i)) for l, i in ok)}

    # ---- E57 six-basis (C2 claim C1 / C2) ----
    reps = [tuple(x) for x in json.load(open(os.path.join(SV, 'e57_six_reps.json')))['reps']]
    cg = {tuple(r['idx']): r for r in jl(os.path.join(SV, 'cg_e57_six.jsonl'))}
    hard = {tuple(r['idx']): r for r in jl(os.path.join(SV, 'hard_e57_six.jsonl'))}
    dead_txt = open(os.path.join(SV, 'dead_list.txt')).read().split()
    dead27 = [tuple(int(t) for t in s.split(',')) for s in dead_txt]
    gt7 = [k for k, r in cg.items() if r.get('lb') is not None and r['lb'] > 7]
    zero = [k for k, r in cg.items() if r.get('lb') is not None and r['lb'] <= 7]
    e = {}
    e['n_reps'] = len(reps)
    e['reps_all_distinct'] = len(set(reps)) == len(reps)
    e['n_cg_records'] = len(cg)
    e['n_cg_lb_gt7'] = len(gt7)
    e['cg_lb_le7'] = [[list(k), cg[k]['lb'], cg[k]['status']] for k in zero]
    e['n_hard'] = len(hard)
    e['n_dead_list'] = len(dead27)
    e['dead_list_in_reps'] = sum(k in set(reps) for k in dead27)
    e['gt7_W_empty_certified'] = sum(('e57', k) in ok for k in gt7)
    e['gt7_not_certified'] = sorted([list(k) for k in gt7 if ('e57', k) not in ok])
    e['hard_certified'] = sum(('e57', k) in ok for k in hard)
    e['dead27_certified'] = sum(('e57', k) in ok for k in dead27)
    e['dead27_not_certified'] = [list(k) for k in dead27 if ('e57', k) not in ok]
    e['dead27_inside_gt7'] = sum(k in set(gt7) for k in dead27)
    e['reps_certified'] = sum(('e57', k) in ok for k in reps)
    e['reps_not_in_cg_or_hard'] = [list(k) for k in reps if k not in cg and k not in hard]
    e['cg_lb_of_gt7_certified'] = Counter(cg[k]['lb'] for k in gt7 if ('e57', k) in ok).most_common(8)
    e['status_of_gt7'] = Counter(cg[k]['status'] for k in gt7)
    k1 = (1, 4, 11, 12, 16, 17)
    e['1-4-11-12-16-17'] = {'in_reps': k1 in set(reps), 'in_gt7': k1 in set(gt7),
                            'cg_lb': cg.get(k1, {}).get('lb'), 'in_dead27': k1 in set(dead27),
                            'certified_W_empty': ('e57', k1) in ok}
    out['e57_six'] = e

    # ---- five-basis untested at I by round one (1,928) ----
    jobs5 = [(l, tuple(i)) for l, i in json.load(open(os.path.join(SV, 'jobs_5x8_cg.json')))]
    dead5 = [(r['lib'], tuple(r['idx'])) for r in jl(os.path.join(SV, 'exact_dead5.jsonl'))]
    f = {}
    f['n_jobs'] = len(jobs5)
    f['n_dead5'] = len(dead5)
    f['dead5_distinct'] = len(set(dead5))
    f['dead5_subset_of_jobs'] = set(dead5) <= set(jobs5)
    f['dead5_certified'] = sum(k in ok for k in dead5)
    f['dead5_not_certified'] = [[l, list(i)] for l, i in dead5 if (l, i) not in ok]
    rest = [k for k in jobs5 if k not in set(dead5)]
    f['non_dead_jobs'] = [[l, list(i), (l, i) in ok] for l, i in rest]
    out['five_untested'] = f

    # ---- near-miss five-basis (1,642) ----
    near = []
    for p in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        for r in jl(os.path.join(SR, p)):
            near.append((r[0], tuple(r[1]), r[2]))
    keys = [(l, i) for l, i, v in near]
    g = {}
    g['n'] = len(near)
    g['distinct'] = len(set(keys))
    g['by_lib'] = Counter(l for l, i, v in near)
    cert = [(l, i, v) for l, i, v in near if (l, i) in ok]
    g['certified'] = len(cert)
    g['not_certified'] = [[l, list(i), v] for l, i, v in near if (l, i) not in ok]
    vals = [v for l, i, v in cert]
    g['cg_values_of_certified'] = {'min': min(vals), 'max': max(vals),
                                   'n_None': sum(v is None for v in vals),
                                   'hist_low': sorted(Counter(vals).items())[:6]}
    g['overlap_with_untested_jobs'] = len(set(keys) & set(jobs5))
    out['near5'] = g

    # ---- all five-basis: union ----
    allfive = set(jobs5) | set(keys)
    out['five_total'] = {'n': len(allfive), 'certified': sum(k in ok for k in allfive),
                         'not_certified': sorted([[l, list(i)] for l, i in allfive if (l, i) not in ok])}
    json.dump(out, open(os.path.join(HERE, 'sets_check.json'), 'w'), indent=1, default=list)
    print(json.dumps(out, indent=1, default=list)[:6000])


if __name__ == '__main__':
    main()
