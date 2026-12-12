#!/usr/bin/env python3
"""Collect the N6 verification outputs into results.json."""
import glob
import json
import os

H = os.path.dirname(os.path.abspath(__file__))


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.exists(p) else []


def main():
    out = {'claim': 'N6', 'labels': {}}
    out['exact'] = json.load(open(os.path.join(H, 'exact_check.json')))
    out['exact']['label'] = 'exact (independent integer arithmetic in Z[sqrt(-3)], Burnside count)'
    out['negative_controls'] = json.load(open(os.path.join(H, 'negative_test.json')))
    out['library_order'] = json.load(open(os.path.join(H, 'order_check.json')))
    wc = {}
    for fn, tag in (('w_check_clarabel.jsonl', 'clarabel'), ('w_check_scs.jsonl', 'scs')):
        for r in jl(os.path.join(H, fn)):
            k = ','.join(map(str, r['idx']))
            wc.setdefault(k, {})[tag] = {'max_abs_support': r['max_abs_support'], 'max_lmin_trace1': r['max_lmin'],
                                         'statuses': sorted(set(r['status'])), 'lmin_status': r['lmin_status']}
    out['W_I3_check'] = {'label': 'numerical (own SOC formulation, cvxpy; Clarabel and SCS)', 'per_orbit': wc}
    out['W_controls'] = jl(os.path.join(H, 'w_check_controls.jsonl'))
    cov = {}
    for p in sorted(glob.glob(os.path.join(H, 'cover_*.json')) + glob.glob(os.path.join(H, 'covt_*_*.json'))):
        r = json.load(open(p))
        k = ','.join(map(str, r['idx']))
        prev = cov.get(k)
        rec = {'best_farley_lb': r['best_farley_lb'], 'converged': r.get('converged'),
               'target_reached': r.get('target_reached', False), 'lp_last': r.get('lp_last'),
               'iters': len(r.get('hist', [])), 'time_s': r['hist'][-1]['t'] if r.get('hist') else None,
               'file': os.path.basename(p)}
        if prev is None or rec['best_farley_lb'] > prev['best_farley_lb']:
            cov[k] = rec
    out['cover_at_I'] = {'label': 'numerical (own column generation; pricing exact over an outer relaxation '
                                  'of the excludable family, so every Farley value is a valid lower bound)',
                         'per_orbit': cov,
                         'n_above_6': sum(1 for v in cov.values() if v['best_farley_lb'] > 6)}
    mc = os.path.join(H, 'mu_check_10-11-13-14-16-18-19.json')
    if os.path.exists(mc):
        out['reprice_track_duals_10-11-13-14-16-18-19'] = json.load(open(mc))
        out['reprice_track_duals_10-11-13-14-16-18-19']['note'] = (
            'track final_mu (entries < 1e-6 zeroed) re-priced with our search; target 6 not completed in 200 s; '
            'heap-top bound only gives Farley 37.2/12.02 = 3.09 (inconclusive, not a contradiction)')
    out['rank_relaxation_test'] = jl(os.path.join(H, 'rank_relax.jsonl'))
    out['not_reproduced_within_cap'] = sorted(k for k, v in cov.items() if v['best_farley_lb'] <= 6)
    json.dump(out, open(os.path.join(H, 'results.json'), 'w'), indent=1)
    print(json.dumps({'exact_certs_verified': out['exact']['certs_verified'],
                      'orbits': out['exact']['burnside_7subset_orbits'],
                      'classes': out['exact']['classify_counts'],
                      'W_I3': {k: max(v.get('clarabel', {}).get('max_abs_support') or 0,
                                      v.get('scs', {}).get('max_abs_support') or 0) for k, v in wc.items()},
                      'cover': {k: v['best_farley_lb'] for k, v in cov.items()}}, indent=1))


if __name__ == '__main__':
    main()
