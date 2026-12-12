#!/usr/bin/env python3
"""Assemble results.json for the Z5 audit from the logs/JSON in this folder."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    ind = json.load(open(os.path.join(HERE, 'indep_check_points.json')))
    per = {}
    tot_rec = tot_dist = tot_I3 = 0
    for f, s in sorted(ind.items()):
        per[f] = {k: s[k] for k in ('name', 'm', 'all_ok', 'n_points', 'n_certified', 'n_distinct_certified',
                                    'n_I3_copies', 'bounds', 'below8', 'cfg_match')}
        tot_rec += s['n_certified']
    # distinct per class (c000 + probe share a class)
    bycls = {}
    for f, s in ind.items():
        bycls.setdefault(s['name'], set())
    import itertools  # noqa: F401
    for f in sorted(glob.glob('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs/pointsG_*.json')):
        c = json.load(open(f))
        for P in c['points']:
            if P.get('lower_bound_settings') is not None:
                bycls[c['name']].add(json.dumps(P['G']))
    dist_cls = {k: len(v) for k, v in bycls.items()}
    tot_dist = sum(dist_cls.values())
    tot_I3 = sum(s['n_I3_copies'] for s in ind.values())
    scans = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'scanW_pointsG_*.json'))):
        d = json.load(open(f))
        far = [(p['label'], p['n_words_far'], p['max_dist']) for p in d['points'] if p.get('n_words_far')]
        scans[d['file']] = {'name': d['name'], 'tol_frobenius_trace1': d['tol'],
                            'n_distinct_points_scanned': sum(1 for p in d['points'] if 'n_words_far' in p),
                            'points_numerically_outside_W': far}
    notin = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'notinW_pointsG_*.json'))):
        d = json.load(open(f))
        sc = json.load(open(os.path.join(HERE, 'scanW_' + d['source'])))
        labs = [p['label'] for p in d['points'] if p['not_in_W_exact']]
        recs = sum(1 + sum(1 for q in sc['points'] if q.get('duplicate_of') == L) for L in labs)
        notin[d['source']] = {'name': d['name'], 'n_records_affected': recs,
                              'points_proven_outside_W_exact': [p['label'] for p in d['points'] if p['not_in_W_exact']],
                              'uncertified_flags': [p['label'] for p in d['points'] if not p['not_in_W_exact']]}
    fourier = {}
    for f in ('pointsG_c000.json', 'pointsG_c000_probe.json'):
        s = ind[f]
        fourier[f] = {'certified': s['n_certified'], 'at_I3': s['n_I3_copies'],
                      'away_from_I3_bound>=8': sum(1 for p in s['points'] if p.get('certified') and not p['is_I3'] and p['bound'] >= 8),
                      'I3_bounds': [p['bound'] for p in s['points'] if p.get('certified') and p['is_I3']]}
    out = {
        'claim': 'Z5',
        'checks': {
            'track_verifier_rerun': 'verify_certs_pointsG.log: 30 of 30 pointsG files OK (system python3, 5.5 min)',
            'independent_exact_checker': 'indep_check_points.py (own Q(omega) arithmetic, own PSD-on-plane test, '
                                         'configuration matched to cfg_eis.json floats): all 30 files all_ok',
            'W_membership_scan': 'scanW.py: distance of each distinct certified point to every single-word cone '
                                 '(own Clarabel SOCP, cross-checked with CVXPY Clarabel and SCS on c036)',
            'not_in_W_certificates': 'certW.py + verify_notinW.py (stdlib exact re-check)',
        },
        'counts': {'certified_point_records': tot_rec, 'distinct_points_per_class_total': tot_dist,
                   'exact_I3_records': tot_I3, 'distinct_per_class': dist_cls},
        'per_file': per,
        'fourier_class': fourier,
        'W_scan': scans,
        'not_in_W_exact': notin,
        'n_points_proven_outside_W': sum(len(v['points_proven_outside_W_exact']) for v in notin.values()),
        'n_records_proven_outside_W': sum(v['n_records_affected'] for v in notin.values()),
        'n_distinct_points_scanned': sum(v['n_distinct_points_scanned'] for v in scans.values()),
    }
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(out['counts'], indent=1))
    print(json.dumps(fourier, indent=1))
    print(json.dumps({k: v['points_numerically_outside_W'] for k, v in scans.items() if v['points_numerically_outside_W']}, indent=1))
    print(json.dumps(notin, indent=1))


if __name__ == '__main__':
    main()
