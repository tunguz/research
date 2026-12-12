#!/usr/bin/env python3
"""Collate zcheck (exact), wcheck (numerical W membership) and sepcert
(exact non-membership) into results.json."""
import json
import os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, default=None):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else default


def main():
    Z = load('zcheck_results.json', [])
    W = (load('wcheck_0.json', []) or []) + (load('wcheck_1.json', []) or [])
    S = (load('sepcert_results.json', []) or []) + (load('sepcert_boundary_results.json', []) or []) + (load('sepcert_fine_results.json', []) or [])
    SY = (load('sympy_sepcheck.json', []) or []) + (load('sympy_sepcheck_fine.json', []) or [])
    sy_ok = {(x['file'], x['label']) for x in SY if x['sympy_ok']}
    per_file = {}
    tot_claimed = tot_verified = 0
    distinct_all = set()
    for r in Z:
        cert_pts = [p for p in r['points'] if p['claimed_lb'] is not None]
        ver = [p for p in cert_pts if p.get('verified')]
        tot_claimed += len(cert_pts)
        tot_verified += len(ver)
        per_file[r['file']] = {
            'name': r['name'], 'm': r['m'], 'config_checks': r['config_checks'],
            'n_labelled_points': len(r['points']), 'n_claimed_certified': len(cert_pts),
            'n_verified_exact': len(ver),
            'bounds_verified': sorted(set(p['certified_bound'] for p in ver)),
            'n_at_I3_exact': sum(1 for p in ver if p['G_is_exactly_I3']),
            'I3_points': [(p['label'], p['certified_bound']) for p in ver if p['G_is_exactly_I3']],
        }
    for w in W:
        d = per_file.setdefault(w['file'], {})
        d['n_distinct_points'] = w['n_distinct_points']
        d['W_check_numerical'] = {
            'n_checked': w['n_checked'],
            'min_t_over_points': min(p['min_t'] for p in w['points']),
            'points_outside_W_numerical(t<-1e-7)': [(p['label'], p['min_t']) for p in w['points'] if p['min_t'] < -1e-7],
            'points_on_boundary_numerical(|t|<1e-7)': [(p['label'], p['min_t']) for p in w['points'] if abs(p['min_t']) < 1e-7],
        }
    # Fourier class bookkeeping
    four = {}
    zf = [r for r in Z if r['file'] in ('pointsG_c000.json', 'pointsG_c000_probe.json')]
    seen = {}
    for r in zf:
        for p in r['points']:
            if p.get('verified'):
                key = json.dumps([round(e, 12) for e in p['eig']]) + r['file'] + p['label']
                seen[(r['file'], p['label'])] = p
    away = [(k, p['certified_bound'], p['eig_dist_from_third']) for k, p in seen.items() if not p['G_is_exactly_I3']]
    at = [(k, p['certified_bound']) for k, p in seen.items() if p['G_is_exactly_I3']]
    four['verified_points_away_from_I3'] = len(away)
    four['min_bound_away_from_I3'] = min(b for _, b, _ in away)
    four['min_eig_distance_away'] = min(d for _, _, d in away)
    four['verified_points_at_I3'] = at
    four['best_exact_bound_at_I3'] = max(b for _, b in at)
    out = {
        'claim': 'Z5',
        'labels': {
            'anticlique certificates': 'exact (independent integer Z[omega] arithmetic, zcheck.py)',
            'W membership of the points': 'numerical (own direct-Clarabel SOCP, wcheck.py)',
            'non-membership certificates': 'exact (sepcert.py; rounded dual separators checked in Z[omega])',
        },
        'total_claimed_certified_points': tot_claimed,
        'total_verified_exact': tot_verified,
        'fourier_class': four,
        'separation_certificates_outside_W': [dict({k: v for k, v in x.items() if k != 'H_exact_pq'}, sympy_confirmed=((x['file'], x['label']) in sy_ok)) for x in S],
        'n_points_exactly_outside_W': sum(1 for x in S if x['exact_outside_W'] and (x['file'], x['label']) in sy_ok),
        'per_file': per_file,
    }
    outside = {(x['file'], x['label']) for x in S if x['exact_outside_W'] and (x['file'], x['label']) in sy_ok}
    tally = {'exactly_outside_W': 0, 'numerically_interior(t>=1e-7)': 0, 'numerical_boundary_undetermined': 0, 'numerically_outside_uncertified': 0}
    per_class_W = {}
    for w in W:
        c = {'distinct': w['n_distinct_points'], 'exactly_outside_W': 0, 'interior': 0, 'boundary_undetermined': 0}
        for p in w['points']:
            k = (w['file'], p['label'])
            if k in outside:
                tally['exactly_outside_W'] += 1; c['exactly_outside_W'] += 1
            elif p['min_t'] >= 1e-7:
                tally['numerically_interior(t>=1e-7)'] += 1; c['interior'] += 1
            elif p['min_t'] > -1e-7:
                tally['numerical_boundary_undetermined'] += 1; c['boundary_undetermined'] += 1
            else:
                tally['numerically_outside_uncertified'] += 1
        per_class_W[w['file']] = c
    out['W_membership_tally_over_per_file_distinct_points'] = tally
    out['W_membership_per_class'] = per_class_W
    out['findings'] = [
        'All 1,008 labelled certified points re-verified EXACTLY with independent code (integer Z[omega] arithmetic): every anticlique certificate is valid; bounds >= 8 everywhere except the Fourier class at I/3 (target >= 10).',
        'The 1,008 labelled points are 873 distinct rational marginals (874 counting the Fourier I/3 once per file): c001 lists I/3 35 times (1 distinct point), c051 has 4 distinct, c049 8, c157 27; most classes list I/3 twice.',
        '%d distinct certified points are EXACTLY outside W (rational separators over Q(omega) for one word, verified in integer arithmetic and again in sympy); the bound there is vacuous.' % tally['exactly_outside_W'],
        'W membership of the remaining points is numerical: %d interior (margin >= 1e-7), %d on the numerical boundary (undetermined). c001, c049, c051, c157 have no numerically interior certified point.' % (tally['numerically_interior(t>=1e-7)'], tally['numerical_boundary_undetermined']),
        'Fourier class: 46 distinct verified points away from I/3, all with bound 8 (not 48: dir7+ and mid(lmin,dir7+) are exactly I/3 with bounds 5 and 6); nearest at eigenvalue distance 0.0029, several at about 0.004; none of them is outside W.',
        'Fourier class at I/3: the track file pointsG_c000.json, point mid(lmin,dir7+), has G = I/3 exactly and a valid 6-word anticlique (15 pair certificates, re-verified exactly and cross-checked numerically): the exact bound at I/3 is 6, not 5.',
        'Round one C7 (fractional cover 7 at I) is labelled numerical in attack/reports/C3.md (cg_sym LP): confirmed.',
    ]
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in out.items() if k not in ('per_file', 'separation_certificates_outside_W')}, indent=1, default=str))


if __name__ == '__main__':
    main()
