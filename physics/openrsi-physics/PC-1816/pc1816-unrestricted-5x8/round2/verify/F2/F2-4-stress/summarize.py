#!/usr/bin/env python3
"""Collect the verification outputs for claim F2-4 into results.json."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(p):
    p = os.path.join(HERE, p)
    return json.load(open(p)) if os.path.exists(p) else None


def last_json_line(p):
    p = os.path.join(HERE, p)
    if not os.path.exists(p):
        return None
    out = None
    for line in open(p):
        line = line.strip()
        if line.startswith('{'):
            try:
                out = json.loads(line)
            except Exception:
                pass
    return out


if __name__ == '__main__':
    res = {'claim': 'F2-4', 'kind': 'numerical', 'verifier': 'F2-4-stress'}
    rep = {}
    for tag in ['I', 'F2', 'Q1', 'CEN']:
        r = last_json_line('repro/run_%s.out' % tag)
        if r is None:
            r = last_json_line('repro/logs/fixed_%s.log' % tag)
        rep[tag] = r
    res['reproduction_track_code'] = {'label': 'numerical (track code copied, ROOT path patched; outputs in repro/)',
                                      'runs': rep}
    cs = load('data/cliques_summary.json')
    res['sample_cliques_independent'] = {'label': 'numerical (independent CVXPY/Clarabel oracle, separator margin)',
                                         'summary': cs,
                                         'files': ['data/cliques_w0.json', 'data/cliques_w1.json']}
    res['robust_clique_search'] = load('data/robust_clique.json')
    res['in_W_fixed_points'] = {**(load('data/inW_a.json') or {}), **(load('data/inW_b.json') or {})}
    for k in list(res['in_W_fixed_points']):
        v = res['in_W_fixed_points'][k]
        v.pop('worst_indep', None)
    res['in_W_samples'] = load('data/inW_samples.json')
    res['Q3_two_sided_independent'] = load('data/check_q3.json')
    for tag in ['I', 'D04', 'F2', 'F2_tol1e-4', 'F3', 'F4', 'F6', 'Q1']:
        r = load('data/dual_indep_%s.json' % tag)
        if r is not None:
            r.pop('best_T', None)
        res['dual_indep_%s' % tag] = r
    fresh = {}
    for mode in ['face', 'random']:
        d = load('data/new_far_%s.json' % mode)
        rc = load('data/recheck_new_%s.json' % mode) or []
        if d is None:
            continue
        pts = d['points']
        final = []
        for k, p in enumerate(pts):
            r = [x for x in rc if x['k'] == k]
            final.append(r[0]['new_clique'] if (p['clique'] < 7 and r) else p['clique'])
        fresh[mode] = {'n_points': len(pts), 'tries': d['tries'], 'W_tests': d['W_tests'],
                       'dist_min': min(p['dist'] for p in pts), 'dist_max': max(p['dist'] for p in pts),
                       'initial_cliques_pool120': sorted(p['clique'] for p in pts),
                       'n_initial_below_7': sum(p['clique'] < 7 for p in pts),
                       'recheck_pool300': [(x['old_clique'], x['new_clique'], x['indep_ok']) for x in rc],
                       'final_min_clique': min(final), 'all_indep_ok': all(p['indep_ok'] for p in pts) and all(x['indep_ok'] for x in rc)}
    res['fresh_adversarial_samples'] = {'label': 'numerical / negative-search (robust threshold d > 1e-5, pairs re-verified with independent oracle)', **fresh}
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1)[:6000])
