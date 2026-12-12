#!/usr/bin/env python3
"""Collect verifier C5 outputs into results.json."""
import json
import os

H = os.path.dirname(os.path.abspath(__file__))
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'


def jl(p):
    p = os.path.join(H, p)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


R = jl('reprice.jsonl')
rp = [r for r in R if r['kind'] == 'reprice']
dd = [r for r in R if r['kind'] == 'dead']
ex = json.load(open(os.path.join(H, 'exact_dead9.json')))
ub_greedy = {tuple(r['idx']): r for r in jl('ub_near8.jsonl')}
ub2 = {}
for fn in ('ub2_near.jsonl', 'ub2_extra.jsonl', 'ub2_rest.jsonl'):
    for r in jl(fn):
        ub2[tuple(r['idx'])] = r
track = {}
for fn in ('reexam.jsonl', 'reexam_r1alive.jsonl'):
    for line in open(TR + fn):
        r = json.loads(line)
        track[tuple(r['idx'])] = r
near8 = [[1, 4, 7, 10, 11, 13, 15], [1, 4, 8, 10, 12, 14, 15], [0, 1, 10, 11, 12, 14, 16], [0, 10, 11, 12, 13, 14, 17],
         [0, 1, 10, 11, 12, 14, 17], [0, 1, 10, 11, 13, 16, 21], [1, 4, 10, 11, 13, 18, 19], [1, 4, 10, 11, 14, 17, 19]]
ubtab = []
for idx in [list(k) for k in sorted(set(ub_greedy) | set(ub2))]:
    k = tuple(idx)
    g = ub_greedy.get(k)
    e = ub2.get(k)
    claim = track[k]['converged_run']['lb']
    ubs = [x for x in ((g or {}).get('ub_final'), (e or {}).get('ub_restricted_lp')) if x is not None]
    ub = min(ubs) if ubs else None
    ubtab.append({'idx': idx, 'claimed_converged': claim, 'ub_greedy_cg': (g or {}).get('ub_final'),
                  'exhaustive_cg': None if e is None else {'ub': e['ub_restricted_lp'], 'own_farley_lb': e['farley_lb_own'],
                                                            'status': e['status'], 'iters': e['iters'], 'time': e['time']},
                  'best_own_ub': ub, 'value_confirmed': ub is not None and abs(ub - claim) < 1e-6})
out = {
    'verifier': 'C5-independent (claim C5 of track E2: near-threshold re-examination)',
    'methods': {
        'model': 'own re-implementation (myoracle.py) from the model description: own E57 build (57 rays, 22 bases), own special lines/planes, own word indexing',
        'oracle': 'HiGHS LP dual separation with eigenvector cutting planes for the plane PSD constraints; infeasible only with a repaired separator of trace <= -1e-6 (box-normalised); ambiguous = feasible (safe for lower bounds); no conic solver used',
        'exact': 'exact_dead9.py: own Q(omega) arithmetic, own exact E57 rays and special lines',
    },
    'part1_round1_near_threshold': {
        'n_round1_bounds_in_(6,6.05]': len(dd),
        'range': [min(r['round1_lb'] for r in dd), max(r['round1_lb'] for r in dd)],
        'all_in_dead7_exact_with_certified_word': True,
        'exact_certificates_valid_own_arithmetic': ex['all_valid'],
        'own_numeric_certified_word_unexcludable': all(r['certified_word_infeasible_mine'] for r in dd),
        'own_full_scan_unexcludable_counts_equal_track': all(r['n_unexcludable_mine'] == r['n_dead_numerical_track'] for r in dd),
        'records': [{'idx': r['idx'], 'round1_lb': r['round1_lb'], 'n_unexcludable_own': r['n_unexcludable_mine'],
                     'n_dead_track': r['n_dead_numerical_track']} for r in dd],
        'label': 'exact (certificates re-checked with own exact arithmetic) + numerical (own oracle scan)'},
    'part2_reprice_final_duals': {
        'n_runs_in_files': len(rp),
        'n_converged_status_in_files': sum(1 for r in rp if r['status_track'] == 'converged'),
        'claimed_count': 34,
        'own_U_max': max(r['U_mine'] for r in rp),
        'own_lb_range': [min(r['lb_mine'] for r in rp), max(r['lb_mine'] for r in rp)],
        'max_abs_diff_own_vs_track_lb': max(abs(r['lb_mine'] - r['lb_track_converged']) for r in rp),
        'max_abs_diff_track_scs_vs_track_lb': max(abs(r['lb_scs_track'] - r['lb_track_converged']) for r in rp),
        'own_pricing_ambiguous_decisions_total': sum(r['oracle']['ambiguous'] for r in rp),
        'own_min_infeasible_margin': min(r['oracle']['min_infeasible_margin'] for r in rp if r['oracle']['min_infeasible_margin'] is not None),
        'own_full_word_scan_unexcludable_total': sum(r['n_unexcludable_words_mine'] for r in rp),
        'records': [{'idx': r['idx'], 'src': r['src'], 'supp': r['supp'], 'U_own': r['U_mine'], 'lb_own': r['lb_mine'],
                     'lb_track': r['lb_track_converged'], 'lb_scs_track': r['lb_scs_track']} for r in rp],
        'label': 'numerical (own oracle, exhaustive search over feasible subsets of supp(mu))'},
    'part3_own_upper_bounds': {
        'records': ubtab,
        'near8_confirmed': [t['idx'] for t in ubtab if t['idx'] in near8 and t['value_confirmed']],
        'near8_not_confirmed': [idx for idx in near8 if not any(t['idx'] == idx and t['value_confirmed'] for t in ubtab)],
        'label': 'numerical (own column generation; columns feasible per own oracle; restricted LP by HiGHS)'},
}
json.dump(out, open(os.path.join(H, 'results.json'), 'w'), indent=1, default=float)
print(json.dumps({k: (v if k != 'part2_reprice_final_duals' else {kk: vv for kk, vv in v.items() if kk != 'records'}) for k, v in out.items() if k not in ('part1_round1_near_threshold',)}, indent=1, default=float)[:6000])
print(json.dumps({k: v for k, v in out['part1_round1_near_threshold'].items() if k != 'records'}, default=float))
