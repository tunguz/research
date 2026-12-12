#!/usr/bin/env python3
"""Independent bookkeeping audit of claim N4 (track N, corrections to round one).
Reads round-one sources directly (not track N's jobs.json) and cross-references
track N's classify.jsonl, wcerts.json (keys only; certificates are re-verified
separately with verify_wempty.py), wcover.jsonl and results.json.
Writes analysis_n4.json in this folder."""
import glob
import json
import os
from collections import Counter

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SV = os.path.join(ROOT, 'attack/povm/survivors/results')
SR = os.path.join(ROOT, 'search/results')
NR = os.path.join(ROOT, 'round2/anystate/results')
HERE = os.path.dirname(os.path.abspath(__file__))


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    out = {}
    certs = json.load(open(os.path.join(NR, 'wcerts.json')))['certificates']
    ckeys = {(c['lib'], tuple(c['idx'])) for c in certs}
    out['n_cert_keys'] = len(ckeys)
    cls = {(r['lib'], tuple(r['idx'])): r for r in jl(os.path.join(NR, 'classify.jsonl'))}
    # classification consistency: empty <=> certificate
    emp = {k for k, r in cls.items() if r['W'] == 'empty'}
    out['classify_empty_eq_cert_keys'] = (emp == ckeys)
    out['cert_keys_not_in_scope'] = sorted([list(k) for k in ckeys - set(cls)])[:10]

    # ---------- A. round-one dead lists ----------
    hard = jl(os.path.join(SV, 'hard_e57_six.jsonl'))
    dead6 = [('e57', tuple(r['idx'])) for r in hard if (r.get('unexcludable_words') or 0) > 0]
    dead5 = [(r['lib'], tuple(r['idx'])) for r in jl(os.path.join(SV, 'exact_dead5.jsonl'))]
    fast = {}
    for p in ('fast_5x8.jsonl', 'fast_5x8_rev.jsonl'):
        for r in jl(os.path.join(SV, p)):
            fast[(r['lib'], tuple(r['idx']))] = r
    dead5_fast = [k for k, r in fast.items() if r.get('method') == 'unexcludable-word']
    out['A_round_one_dead'] = {
        'e57_six_hard_list': len(dead6), 'e57_six_hard_list_certified_W_empty': sum(1 for k in dead6 if k in ckeys),
        'e57_six_hard_missing': [list(k) for k in dead6 if k not in ckeys],
        'five_exact_dead5': len(dead5), 'five_exact_dead5_distinct': len(set(dead5)),
        'five_exact_dead5_certified_W_empty': sum(1 for k in set(dead5) if k in ckeys),
        'five_exact_dead5_missing': [list(k) for k in set(dead5) if k not in ckeys],
        'five_fast_unexcludable': len(dead5_fast),
        'five_fast_unexcludable_certified': sum(1 for k in dead5_fast if k in ckeys),
        'five_fast_unexcludable_missing': [list(k) for k in dead5_fast if k not in ckeys][:20],
        'fast_dead_eq_exact_dead5': set(dead5_fast) == set(dead5)}
    # dead_list.txt (round one) - what is it, and is every entry W-empty?
    dl = open(os.path.join(SV, 'dead_list.txt')).read().split()
    dlk = [tuple(int(t) for t in s.split(',')) for s in dl]
    out['A_dead_list_txt'] = {'n': len(dlk), 'sizes': dict(Counter(len(k) for k in dlk)),
                              'in_scope_as_e57': sum(1 for k in dlk if ('e57', k) in cls),
                              'in_scope_as_e57_certified': sum(1 for k in dlk if ('e57', k) in ckeys),
                              'in_scope_as_e57_not_certified': [list(k) for k in dlk if ('e57', k) in cls and ('e57', k) not in ckeys]}
    # Every in-scope configuration that is dead at I according to track N's own classification
    deadI_notempty = [[k[0], list(k[1]), r['W']] for k, r in cls.items() if r['W'] == 'nonempty-without-I']
    out['A_track_N_dead_at_I_but_W_nonempty'] = deadI_notempty

    # ---------- C. E57 six-basis vs round one bounds ----------
    reps = json.load(open(os.path.join(SV, 'e57_six_reps.json')))['reps']
    cg = {tuple(r['idx']): r for r in jl(os.path.join(SV, 'cg_e57_six.jsonl'))}
    gt7 = [tuple(i) for i in reps if tuple(i) in cg and (cg[tuple(i)].get('lb') or 0) > 7]
    st = Counter(cg[k]['status'] for k in gt7)
    out['C_e57_six'] = {'n_reps': len(reps), 'n_cg': len(cg), 'n_lb_gt7': len(gt7), 'status_of_gt7': dict(st),
                        'lb_gt7_min': min(cg[k]['lb'] for k in gt7), 'lb_gt7_max': max(cg[k]['lb'] for k in gt7),
                        'gt7_W_empty_certified': sum(1 for k in gt7 if ('e57', k) in ckeys),
                        'gt7_W_class': dict(Counter(cls[('e57', k)]['W'] for k in gt7)),
                        'gt7_not_empty': [[list(k), cls[('e57', k)]['W'], cg[k]['lb']] for k in gt7 if ('e57', k) not in ckeys],
                        'cg_status_all': dict(Counter(r['status'] for r in cg.values())),
                        'reps_not_in_cg_or_hard': [list(i) for i in reps if tuple(i) not in cg and ('e57', tuple(i)) not in set(dead6)]}
    # round-one lb values of the W-empty ones (were they finite?)
    out['C_e57_six']['lb_of_W_empty_gt7'] = dict(Counter(round(cg[k]['lb'], 3) for k in gt7 if ('e57', k) in ckeys).most_common(12))
    # did round one's cg columns include singleton columns? look at hist / maxcol
    out['C_e57_six']['example_hist_W_empty'] = [[list(k), cg[k].get('hist')[:2], cg[k].get('maxcol')] for k in gt7 if ('e57', k) in ckeys][:3]

    # ---------- D. near-miss five-basis ----------
    near = []
    for p in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        near += jl(os.path.join(SR, p))
    nk = [(r[0], tuple(r[1]), r[2]) for r in near]
    nd = {}
    for lib, idx, v in nk:
        nd.setdefault((lib, idx), []).append(v)
    out['D_near5'] = {'n_rows': len(nk), 'n_distinct': len(nd), 'libs': dict(Counter(k[0] for k in nd)),
                      'n_W_empty_certified': sum(1 for k in nd if k in ckeys),
                      'cg_values_W_empty_min': min(min(v) for k, v in nd.items() if k in ckeys),
                      'cg_values_W_empty_hist': dict(Counter(round(min(v), 3) for k, v in nd.items() if k in ckeys).most_common(10)),
                      'not_empty': [[k[0], list(k[1]), nd[k], cls[k]['W']] for k in nd if k not in ckeys],
                      'example_row': near[0][:3] + ['...'] if isinstance(near[0], list) else None}

    # ---------- E. C2's five E57 orbits with subset bounds ----------
    sub = [(k, r) for k, r in fast.items() if r.get('method') == 'subset']
    cov = {}
    for r in jl(os.path.join(NR, 'wcover.jsonl')):
        if 'err' in r:
            continue
        cov[(r['lib'], tuple(r['idx']))] = r
    res = json.load(open(os.path.join(NR, 'results.json')))
    ne = {(e['lib'], tuple(e['idx'])): e for e in res['nonempty_W']}
    E = []
    for k, r in sub:
        c = cov.get(k)
        e = ne.get(k, {})
        E.append({'lib': k[0], 'idx': list(k[1]), 'round_one_subset_lb': r['lb'], 'W': cls[k]['W'] if k in cls else None,
                  'tmax': cls[k].get('tmax'), 'max_abs_support': cls[k].get('max_abs_support'),
                  'centre_cover': None if c is None else {kk: c['covers'][0].get(kk) for kk in ('lb', 'complete', 'lp_restricted', 'iters')},
                  'min_point_lb': None if c is None else c.get('min_point_lb'),
                  'single_round_robust': None if c is None else c.get('robust'),
                  'robust_cg': e.get('robust_cg'), 'best_robust_lb_all_W': e.get('best_robust_lb_all_W')})
    out['E_c2_five_e57_orbits'] = E
    out['E_crosscheck_cg_old'] = jl(os.path.join(NR, 'crosscheck_cg_old.jsonl'))
    json.dump(out, open(os.path.join(HERE, 'analysis_n4.json'), 'w'), indent=1, default=str)
    print(json.dumps(out, indent=1, default=str)[:20000])


if __name__ == '__main__':
    main()
