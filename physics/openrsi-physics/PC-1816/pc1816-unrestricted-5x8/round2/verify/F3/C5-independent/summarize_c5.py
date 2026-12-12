#!/usr/bin/env python3
"""Summarise the C5 independent re-check into results.json (verifier folder)."""
import glob
import json
import os

OUT = os.path.dirname(os.path.abspath(__file__))
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
FLAG = ('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10')


def main():
    res = [json.loads(l) for l in open(os.path.join(OUT, 'pair_results.jsonl'))]
    by = {}
    for r in res:
        by.setdefault((r['name'], r['point']), []).append(r)
    dup_consistent = all(len({(x['size'], x['pairs_certified'], x['certified_clique']) for x in v}) == 1 for v in by.values())
    flag_runs = []
    for fn in sorted(glob.glob(os.path.join(OUT, 'clique_flag_seed*.json'))):
        flag_runs.append(json.load(open(fn)))
    flag_best = 0
    flag_track9 = None
    for fr in flag_runs:
        if fr.get('best_all_certified'):
            flag_best = max(flag_best, fr['best_size'])
        flag_track9 = (fr['track_set_pairs_certified'], fr['track_set_pairs'], fr['track_set_min_margin'])
    points = []
    for (nm, pt), v in by.items():
        r = v[0]
        near = any(x['file'].startswith('points2_near') for x in v)
        lb = max(x['certified_clique'] for x in v)
        lb_src = 'record set'
        if (nm, pt) == FLAG and flag_best > lb:
            lb, lb_src = flag_best, 'own clique search / track 9-set (clique_flag.py)'
        points.append({'name': nm, 'point': pt, 'm': r['m'], 'target': r['target'], 't': r['t'], 'near': near,
                       'claimed_indep_lb': r['claimed_indep_lb'], 'size': r['size'], 'pairs': r['pairs'],
                       'pairs_certified': r['pairs_certified'], 'record_clique': r['certified_clique'],
                       'certified_lb': lb, 'lb_source': lb_src, 'min_margin': r['min_margin'],
                       'n_lp_fallback': r.get('n_lp_fallback'), 'failed': r['failed'],
                       'above_target': lb > r['target']})
    track = json.load(open(os.path.join(FAM, 'results.json')))
    trow = {row['orbit']: row for row in track['table'] if row.get('W_type') == 'larger than {I/3}'}
    orbits = {}
    for p in points:
        o = orbits.setdefault(p['name'], {'m': p['m'], 'target': p['target'], 'n_points': 0, 'min_certified_lb': 10 ** 9,
                                          'min_at': None, 'all_above_target': True})
        o['n_points'] += 1
        if p['certified_lb'] < o['min_certified_lb']:
            o['min_certified_lb'], o['min_at'] = p['certified_lb'], p['point']
        o['all_above_target'] &= p['above_target']
    for nm, o in orbits.items():
        tr = trow.get(nm, {})
        mc = tr.get('min_cover_over_W_points', {})
        o['track_min_over_non_I_points'] = mc.get('min_over_non_I_points') if isinstance(mc, dict) else None
        o['track_I3_value'] = (tr.get('cover_at_I') or {}).get('lower_bound') if isinstance(tr.get('cover_at_I'), dict) else None
        o['track_points_tested'] = tr.get('points_tested')
        o['matches_track_min'] = (o['track_min_over_non_I_points'] is not None and
                                  abs(o['min_certified_lb'] - o['track_min_over_non_I_points']) < 1e-9)
    main_pts = [p for p in points if not p['near']]
    near_pts = [p for p in points if p['near']]
    allpairs = sum(p['pairs'] for p in points)
    cert = sum(p['pairs_certified'] for p in points)
    summary = {
        'claim': 'C5 (track F3): lower bounds above T(m) at the 329 non-I tested points of the 24 larger-W orbits',
        'label': 'numerical (NNLS active-set + HiGHS LP cutting planes; post-hoc verified separator margins)',
        'records_checked': len(res), 'distinct_points': len(points), 'duplicates_consistent': dup_consistent,
        'orbits': len(orbits), 'main_points': len(main_pts), 'near_points': len(near_pts),
        'pairs_checked_distinct_points': allpairs, 'pairs_certified_distinct_points': cert,
        'min_margin_overall': min(p['min_margin'] for p in points if p['min_margin'] is not None),
        'points_with_failed_pairs': [(p['name'], p['point'], p['size'], p['record_clique']) for p in points if p['failed']],
        'points_not_above_target': [(p['name'], p['point'], p['certified_lb'], p['target']) for p in points if not p['above_target']],
        'range_main': [min(p['certified_lb'] for p in main_pts), max(p['certified_lb'] for p in main_pts)],
        'range_near': [min(p['certified_lb'] for p in near_pts), max(p['certified_lb'] for p in near_pts)],
        'tight_points_lb_eq_target_plus_1': [(p['name'], p['point'], p['certified_lb'], p['min_margin']) for p in points if p['certified_lb'] == p['target'] + 1],
        'flag_point': {'track_9set_certified_pairs': flag_track9, 'own_best_certified_clique': flag_best,
                       'runs': [{k: fr.get(k) for k in ('seed', 'best_size', 'best_all_certified', 'best_min_margin', 'pair_tests', 'seconds', 'best_clique')} for fr in flag_runs]},
        'orbits_all_above_target': all(o['all_above_target'] for o in orbits.values()),
        'orbits_min_matches_track': sum(o['matches_track_min'] for o in orbits.values()),
    }
    extra = {}
    for fn, key in (('point_check.json', 'point_check'), ('diag_clique15.json', 'flag_clique15_third_opinion'), ('frac_flag.json', 'flag_fractional_pairwise')):
        pth = os.path.join(OUT, fn)
        if os.path.exists(pth):
            d = json.load(open(pth))
            extra[key] = d.get('summary', {k: v for k, v in d.items() if k not in ('S', 'mu_support', 'rows')})
    ca = []
    for fn in sorted(glob.glob(os.path.join(OUT, 'clique_any_*.json'))):
        d = json.load(open(fn))
        ca.append({k: d.get(k) for k in ('name', 'point', 'target', 'record_indep_lb', 'best_size', 'best_all_certified', 'best_min_margin', 'seconds', 'best_clique')})
    extra['own_clique_searches'] = ca
    rr = os.path.join(OUT, 'robust_recheck.json')
    if os.path.exists(rr):
        d = json.load(open(rr))
        extra['robust_recheck_threshold_1e-6'] = {'points': len(d['points']), 'all_above_target': d['all_above_target'], 'min_gap_above_target': d['min_gap'],
                                                  'min_certified_clique': min(o['certified_clique'] for o in d['points']) if d['points'] else None}
    tight_borderline = [p for p in points if p['failed'] and p['certified_lb'] <= p['target'] + 2]
    summary['borderline_pairs_at_points'] = sum(len(p['failed']) for p in points)
    summary['borderline_points_effect'] = [(p['name'], p['point'], p['claimed_indep_lb'], p['record_clique'], p['target']) for p in points if p['failed']]
    summary['borderline_affects_conclusion'] = bool(tight_borderline)
    summary['extra'] = extra
    json.dump({'summary': summary, 'orbits': orbits, 'points': points}, open(os.path.join(OUT, 'results.json'), 'w'), indent=1)
    print(json.dumps(summary, indent=1))
    for nm, o in sorted(orbits.items()):
        print(nm, o['m'], o['target'], o['n_points'], 'min', o['min_certified_lb'], o['min_at'], 'track', o['track_min_over_non_I_points'], 'I3', o['track_I3_value'])


if __name__ == '__main__':
    main()
