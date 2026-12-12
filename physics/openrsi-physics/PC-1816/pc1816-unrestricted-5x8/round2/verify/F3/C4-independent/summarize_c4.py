#!/usr/bin/env python3
"""Collect class_/extent_/scs_ json files, compare with the track's data/wclass.json, write results.json."""
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import c4lib as L  # noqa: E402

tw = json.load(open(L.FAM + '/data/wclass.json'))
cls = {}
for f in glob.glob(os.path.join(HERE, 'data', 'class_*.json')):
    r = json.load(open(f)); cls[r['name']] = r
ext = {}
for f in glob.glob(os.path.join(HERE, 'data', 'extent_*.json')):
    r = json.load(open(f)); ext[r['name']] = r
scs = {}
for f in glob.glob(os.path.join(HERE, 'data', 'scs_*.json')):
    r = json.load(open(f)); scs[r['name']] = r

rows = []
agree = 0
bym = {}
for nm in sorted(cls):
    r = cls[nm]; t = tw[nm]
    same = (r['W_type'] == t['W_type'])
    agree += same
    if r['W_type'] == 'larger than {I/3}':
        bym[r['m']] = bym.get(r['m'], 0) + 1
    # per-direction comparison of support values with the track
    dmax = 0.0
    tmap = {'sym01': 'offdiag_3', 'asym01': 'offdiag_4', 'sym02': 'offdiag_5', 'asym02': 'offdiag_6',
            'sym12': 'offdiag_7', 'asym12': 'offdiag_8', 'l3': 'l3', 'l8': 'l8'}
    for key, e in r['support'].items():
        lab, sg = key[:-2], int(key[-2:])
        tk = tmap[lab]
        # the track's offdiag_4/6/8 use +2 Im G_ij while asym uses Tr(lambda G) = -2 Im G_ij, but the track
        # uses rays u while this code uses steered rays conj(u), so W_mine = conj(W_track): the two sign
        # flips cancel and the keys correspond with the same sign
        tsg = sg
        tv = t['support'].get('%s%+d' % (tk, tsg))
        if tv is not None and 'primal_value' in e:
            dmax = max(dmax, abs(tv - e['primal_value']))
    row = {'name': nm, 'm': r['m'], 'my_W_type': r['W_type'], 'track_W_type': t['W_type'], 'agree': same,
           'I3_in_W_residual': r['I3_in_W']['max_residual'],
           'max_cert_upper_bound': r['max_cert_bound'], 'max_primal_lower_bound': r['max_primal_value'],
           'track_max_abs_support': t['max_abs_support'], 'max_abs_diff_vs_track_per_direction': dmax,
           'my_16dir_maximiser_eig_range': r['ext_eig_range'],
           'my_16dir_max_purity': r['ext_max_purity']}
    if nm in ext:
        e = ext[nm]
        row['extent_lambda_max'] = e['lambda_max']['best']
        row['extent_lambda_min'] = e['lambda_min']['best']
        row['extent_lambda_max_point_res'] = e['lambda_max']['res']
        row['extent_lambda_min_point_res'] = e['lambda_min']['res']
        row['extent_max_purity'] = max(p['final']['purity'] for p in e['purity'])
        row['extent_min_s3_over_s1'] = min(e['lambda_max']['point']['s3_over_s1'], e['lambda_min']['point']['s3_over_s1'])
    if nm in scs:
        row['scs_max_abs_support'] = scs[nm]['max_abs_value']
        row['scs_max_support'] = scs[nm]['max_value']
    rows.append(row)

out = {'claim': 'C4 (track F3): W classification of the 30 nonempty-W Fourier phase-copy orbits',
       'n_orbits_checked': len(cls), 'n_agree_with_track': agree,
       'counts_my_W_type': {k: sum(1 for r in rows if r['my_W_type'] == k) for k in set(r['my_W_type'] for r in rows)},
       'larger_W_by_m': bym, 'rows': rows}
I3 = [r for r in rows if r['my_W_type'] == '{I/3}']
LG = [r for r in rows if r['my_W_type'] == 'larger than {I/3}']
if I3:
    out['W_eq_I3_max_certified_support_upper_bound'] = max(r['max_cert_upper_bound'] for r in I3)
if LG:
    out['larger_W_max_support_range'] = [min(r['max_primal_lower_bound'] for r in LG), max(r['max_primal_lower_bound'] for r in LG)]
    out['larger_W_16dir_maximiser_eig_range'] = [min(r['my_16dir_maximiser_eig_range'][0] for r in LG),
                                                 max(r['my_16dir_maximiser_eig_range'][1] for r in LG)]
    if all('extent_lambda_max' in r for r in LG):
        out['larger_W_extent_eig_range_found'] = [min(r['extent_lambda_min'] for r in LG), max(r['extent_lambda_max'] for r in LG)]
        out['larger_W_extent_max_purity_found'] = max(r['extent_max_purity'] for r in LG)
        out['larger_W_extent_min_s3_over_s1'] = min(r['extent_min_s3_over_s1'] for r in LG)
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'rows'}, indent=1))
for r in rows:
    print(r['name'], r['m'], r['my_W_type'], 'agree' if r['agree'] else 'DISAGREE', 'ub %.2e lb %.4f track %.4f diff %.1e' % (
        r['max_cert_upper_bound'], r['max_primal_lower_bound'], r['track_max_abs_support'], r['max_abs_diff_vs_track_per_direction']),
        'eig16', [round(x, 4) for x in r['my_16dir_maximiser_eig_range']],
        ('ext [%.4f, %.4f] pur %.4f' % (r['extent_lambda_min'], r['extent_lambda_max'], r['extent_max_purity'])) if 'extent_lambda_max' in r else '',
        ('scs %.1e' % r['scs_max_abs_support']) if 'scs_max_abs_support' in r else '')

# ---- extra checks: multistart extent, outer bound, SCS, all-six validation, robust point, emptiness split
ext2 = {}
for f in glob.glob(os.path.join(HERE, 'data', 'extent2_*.json')):
    r = json.load(open(f)); ext2[r['name']] = r
ob = json.load(open(os.path.join(HERE, 'data', 'outer_bound.json'))) if os.path.exists(os.path.join(HERE, 'data', 'outer_bound.json')) else {}
extra = {}
if ext2:
    extra['multistart_extent'] = {'n_orbits': len(ext2), 'nstart_per_mode': 5,
                                  'lambda_max_found': max(max(r['lambda_max'] for r in ext2.values()), out.get('larger_W_extent_eig_range_found', [0, 0])[1]),
                                  'lambda_min_found': min(min(r['lambda_min'] for r in ext2.values()), out.get('larger_W_extent_eig_range_found', [1, 1])[0]),
                                  'max_purity_found': max(max(r['purity'] for r in ext2.values()), out.get('larger_W_extent_max_purity_found', 0)),
                                  'min_s3_over_s1_found': min(min(r['min_s3_over_s1'] for r in ext2.values()), out.get('larger_W_extent_min_s3_over_s1', 1)),
                                  'orbits_with_lambda_max_above_0.410': sorted(set([nm for nm, r in ext2.items() if r['lambda_max'] > 0.4103] +
                                                                                [r['name'] for r in rows if r.get('extent_lambda_max', 0) > 0.4103]))}
if ob:
    extra['certified_outer_bound'] = {'label': 'floating-point dual certificates + spectral-disk grid scan',
                                      'eig_outer_interval': [min(v['eig_outer_interval'][0] for v in ob.values()), max(v['eig_outer_interval'][1] for v in ob.values())],
                                      'min_s3_over_s1_lower_bound': min(v['min_s3_over_s1'] for v in ob.values()),
                                      'min_triangle_slack': min(v['min_triangle_slack_s2+s3-s1'] for v in ob.values()),
                                      'state_conditions_cut_nothing_all_24': all(v['state_conditions_cut_nothing'] for v in ob.values()),
                                      'note': 'condition (ii) tested with the conservative threshold 1/(2|X|) >= 1/(2(|X|+|Y|))'}
for fname, key in (('allsix_check.json', 'allsix_validation'), ('robust_point.json', 'robust_high_eigenvalue_points'), ('empty_check.json', None)):
    p = os.path.join(HERE, 'data', fname)
    if os.path.exists(p):
        d = json.load(open(p))
        if key:
            extra[key] = d
        else:
            extra['emptiness_split_check'] = {'n': len(d), 'n_agree': sum(e['agree'] for e in d.values()),
                                              'n_feasible': sum(e['status'] in ('optimal', 'optimal_inaccurate') for e in d.values())}
if scs:
    extra['scs_second_solver'] = {nm: {'max_abs_support': r['max_abs_value'], 'max_support': r['max_value']} for nm, r in scs.items()}
out['extra'] = extra
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in extra.items() if k not in ('robust_high_eigenvalue_points',)}, indent=1)[:4000])
