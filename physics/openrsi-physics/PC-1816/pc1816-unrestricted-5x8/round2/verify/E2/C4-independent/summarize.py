#!/usr/bin/env python3
"""Compile results.json for verifier C4 (all numbers recomputed by my own scripts;
track files are only read for comparison)."""
import collections
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/wset7.jsonl'
TN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate/results/classify_e57_seven.jsonl'


def load(p):
    p = os.path.join(HERE, p)
    if not os.path.exists(p):
        return []
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    track = {tuple(d['idx']): d for d in (json.loads(l) for l in open(TR))}
    cls = json.load(open(os.path.join(HERE, 'track_classes.json')))
    tclass = {}
    for k in ('I3', 'amb', 'larger'):
        for i in cls[k]:
            tclass[tuple(i)] = k
    mine = {tuple(d['idx']): d for d in load('w143_tol1e-8.jsonl')}
    fb12 = load('fullbound_nonlarger12_tol1e-10.jsonl')
    fb131 = load('fullbound_larger131_argmax_tol1e-10.jsonl')
    cm = {tuple(d['idx']): d for d in load('centroid_margin.jsonl')}
    out = {'verifier': 'C4 independent (own code: wlib.py, run_w.py, full_bound.py, centroid_margin.py, full_master.py)',
           'library_check': json.load(open(os.path.join(HERE, 'xcheck_lib.json')))}
    # ---- my cutting-plane run
    rows = []
    for idx, d in mine.items():
        t = track[idx]
        tdir = {(x['k'], x['sign']): x['ext'] for x in t['directions']}
        mdir = {(x['k'], x['sign']): x['ext'] for x in d['directions']}
        diffs = [abs(mdir[k] - tdir[k]) for k in mdir]
        rows.append({'idx': list(idx), 'track_class': tclass[idx], 'alive_maxdist_I3': d['maxdist_at_I3_allwords'],
                     'my_max_ext': d['max_ext'], 'track_max_ext': t['max_ext'],
                     'my_max_ext_converged': d.get('max_ext_converged'),
                     'all_converged': d['all_converged'],
                     'n_dirs_not_converged': sum(1 for x in d['directions'] if not x['converged']),
                     'max_abs_dir_diff': max(diffs),
                     'my_witness_maxdist': d.get('my_witness', {}).get('maxdist_allwords'),
                     'my_witness_dist': d.get('my_witness', {}).get('dist_from_I3'),
                     'my_witness_schmidt_ok': (d.get('my_witness', {}).get('s1_lt_s2_plus_s3') and d.get('my_witness', {}).get('s1_le_26_s3')) if 'my_witness' in d else None,
                     'track_witness_maxdist_mine': d.get('track_witness_check', {}).get('maxdist_allwords'),
                     'track_witness_schmidt_ok': (d['track_witness_check']['s1_lt_s2_plus_s3'] and d['track_witness_check']['s1_le_26_s3']) if 'track_witness_check' in d else None,
                     'track_witness_dist': d.get('track_witness_check', {}).get('dist_from_I3')})
    out['cutting_plane_run'] = {'orbits_done': len(rows), 'tol_dist': 1e-8, 'seed': 7}
    by = collections.defaultdict(list)
    for r in rows:
        by[r['track_class']].append(r)
    out['alive_check'] = {'n': len(rows), 'max_over_orbits_of_maxdist_at_I3': max(r['alive_maxdist_I3'] for r in rows) if rows else None}
    L = by['larger']
    if L:
        out['larger131_my_run'] = {
            'n': len(L),
            'my_max_ext_min': min(r['my_max_ext'] for r in L), 'my_max_ext_max': max(r['my_max_ext'] for r in L),
            'my_max_ext_converged_min': min(r['my_max_ext_converged'] for r in L if r['my_max_ext_converged'] is not None),
            'track_max_ext_min': min(r['track_max_ext'] for r in L), 'track_max_ext_max': max(r['track_max_ext'] for r in L),
            'max_abs_diff_my_vs_track_max_ext': max(abs(r['my_max_ext'] - r['track_max_ext']) for r in L),
            'max_abs_diff_any_direction_vs_track': max(r['max_abs_dir_diff'] for r in L),
            'n_with_all_16_converged': sum(1 for r in L if r['all_converged']),
            'max_my_witness_maxdist_allwords': max(r['my_witness_maxdist'] for r in L if r['my_witness_maxdist'] is not None),
            'min_my_witness_dist_from_I3': min(r['my_witness_dist'] for r in L if r['my_witness_dist'] is not None),
            'all_my_witness_schmidt_ok': all(r['my_witness_schmidt_ok'] for r in L),
            'n_track_witness_checked': sum(1 for r in L if r['track_witness_maxdist_mine'] is not None),
            'max_track_witness_maxdist_allwords_by_my_oracle': max(r['track_witness_maxdist_mine'] for r in L if r['track_witness_maxdist_mine'] is not None),
            'all_track_witness_schmidt_ok': all(r['track_witness_schmidt_ok'] for r in L if r['track_witness_schmidt_ok'] is not None),
            'min_track_witness_dist_from_I3': min(r['track_witness_dist'] for r in L if r['track_witness_dist'] is not None),
        }
    for k in ('I3', 'amb'):
        if by[k]:
            out[k + '_my_run'] = [{kk: r[kk] for kk in ('idx', 'my_max_ext', 'track_max_ext', 'all_converged', 'n_dirs_not_converged',
                                                       'max_abs_dir_diff', 'track_witness_maxdist_mine')} for r in by[k]]
    # ---- full-W dual bounds
    if fb12:
        per = collections.defaultdict(list)
        for r in fb12:
            per[tuple(r['idx'])].append(r)
        out['fullW_dual_bounds_nonlarger12'] = []
        for idx, rs in per.items():
            out['fullW_dual_bounds_nonlarger12'].append({
                'idx': list(idx), 'track_class': tclass[idx], 'n_dirs': len(rs),
                'max_upper_bound_16dirs': max(r['upper_bound'] for r in rs),
                'max_primal_ext_16dirs': max(r['primal_ext'] for r in rs),
                'track_max_ext': track[idx]['max_ext'],
                'statuses': dict(collections.Counter(r['status'] for r in rs))})
    if fb131:
        out['fullW_argmax_larger131'] = {
            'n': len(fb131),
            'max_abs_primal_minus_track': max(abs(r['primal_ext'] - r['track_ext']) for r in fb131),
            'max_upper_minus_primal': max(r['upper_bound'] - r['primal_ext'] for r in fb131),
            'min_primal_ext': min(r['primal_ext'] for r in fb131), 'max_primal_ext': max(r['primal_ext'] for r in fb131),
            'min_upper_bound': min(r['upper_bound'] for r in fb131), 'max_upper_bound': max(r['upper_bound'] for r in fb131),
            'statuses': dict(collections.Counter(r['status'] for r in fb131))}
    if cm:
        vals = [d for i, d in cm.items() if tclass[i] == 'larger']
        if vals:
            out['SUPERSEDED_identity_margin_membership_only_larger'] = {'note': 'flawed test (I lies in K_w, so it certifies membership only; some solves failed); superseded by interior_certificate_centroid', 
                'n': len(vals), 'min_over_orbits_of_min_margin': min(d['min_margin'] for d in vals),
                'max_residual': max(d['max_residual'] for d in vals),
                'n_positive_margin_gt_1e-6': sum(1 for d in vals if d['min_margin'] > 1e-6),
                'min_dist_centroid_from_I3': min(d['dist_centroid_from_I3'] for d in vals),
                'all_schmidt_ok': all(d['s1_lt_s2_plus_s3'] and d['s1_le_26_s3'] for d in vals)}
    # ---- scaling study
    sc = load('full_master_scaling.jsonl')
    if sc:
        tab = collections.defaultdict(dict)
        for r in sc:
            tab['%s k=%d s=%d' % (r['idx'], r['k'], r['sign'])]['%.0e' % r['tol']] = [r['ext'], r['status']]
        out['tolerance_scaling_fullW_primal'] = tab

    # ---- tighter bounds for the ambiguous orbits (min over tolerances incl. the 1e-10 run)
    at = load('amb_tight_bounds.jsonl')
    if at or fb12:
        best = {}
        for r in at + [r for r in fb12 if tclass[tuple(r['idx'])] == 'amb']:
            key = (tuple(r['idx']), r['k'], r['sign'])
            if key not in best or r['upper_bound'] < best[key][0]:
                best[key] = (r['upper_bound'], r['tol'], r['status'])
        per = collections.defaultdict(list)
        for (idx, k, s_), v in best.items():
            per[idx].append({'k': k, 'sign': s_, 'best_upper_bound': v[0], 'tol': v[1], 'status': v[2]})
        out['ambiguous_best_dual_bounds'] = {str(list(i)): {'max_over_16': max(x['best_upper_bound'] for x in v),
                                                             'n_dirs': len(v),
                                                             'n_dirs_below_1e-6': sum(1 for x in v if x['best_upper_bound'] < 1e-6),
                                                             'track_max_ext': track[i]['max_ext'], 'per_dir': sorted(v, key=lambda x: (x['k'], -x['sign']))}
                                             for i, v in per.items()}
    tc = load('tangent_cone.jsonl')
    if tc:
        per = collections.defaultdict(list)
        for r in tc:
            per[tuple(r['idx'])].append(r)
        out['tangent_cone_at_I3'] = {str(list(i)): {'track_class': tclass[i], 'n_dirs': len(v),
                                                    'max_tangent_value': max(x['tangent_value'] for x in v),
                                                    'n_dirs_tangent_gt_1e-4': sum(1 for x in v if x['tangent_value'] > 1e-4),
                                                    'values': [[x['k'], x['sign'], x['tangent_value'], x['status']] for x in v]}
                                     for i, v in per.items()}
    wr = load('witness_recheck.jsonl')
    if wr:
        L2 = [r for r in wr if tclass[tuple(r['idx'])] == 'larger']
        out['witness_robust_recheck_larger'] = {
            'n': len(L2),
            'max_my_witness_robust_maxdist': max(r['my_witness']['robust_maxdist'] for r in L2 if 'my_witness' in r),
            'max_track_witness_robust_maxdist': max(r['track_witness']['robust_maxdist'] for r in L2 if 'track_witness' in r),
            'n_my_witness_le_1e-8': sum(1 for r in L2 if 'my_witness' in r and r['my_witness']['robust_maxdist'] <= 1e-8),
            'n_track_witness_le_1e-8': sum(1 for r in L2 if 'track_witness' in r and r['track_witness']['robust_maxdist'] <= 1e-8),
            'min_my_witness_dist_from_I3': min(r['my_witness']['dist_from_I3'] for r in L2 if 'my_witness' in r)}

    # ---- interior-point certificate (reference C_w in int K_w); identity margin is membership-only
    ci = {tuple(d['idx']): d for d in load('centroid_interior.jsonl')}
    if ci:
        res = {}
        for k in ('larger', 'amb', 'I3'):
            v = [d for i, d in ci.items() if tclass[i] == k]
            res[k] = {'n': len(v), 'n_interior_margin_gt_1e-4': sum(1 for d in v if d['min_interior_margin'] > 1e-4),
                      'min_interior_margin': min(d['min_interior_margin'] for d in v),
                      'max_interior_margin': max(d['min_interior_margin'] for d in v),
                      'max_residual': max(d['max_residual'] for d in v),
                      'max_interior_margin_at_I3': max(d['min_interior_margin_at_I3'] for d in v)}
        lowdim = []
        for i, d in ci.items():
            if tclass[i] == 'larger' and d['min_interior_margin'] <= 1e-4:
                ex = {(x['k'], x['sign']): x['ext'] for x in mine[i]['directions']}
                lowdim.append({'idx': list(i), 'interior_margin': d['min_interior_margin'],
                               'flat_k_both_signs_below_1e-6': [k for k in range(8) if ex[(k, 1)] < 1e-6 and ex[(k, -1)] < 1e-6],
                               'my_max_ext': mine[i]['max_ext']})
        res['larger_lower_dimensional_W'] = lowdim
        out['interior_certificate_centroid'] = res
    sc1 = load('scs_cross.jsonl') + load('scs_lowdim.jsonl')
    if sc1:
        out['scs_crosscheck'] = [{k: r[k] for k in ('idx', 'k', 'sign', 'scs_ext', 'scs_status', 'eq_resid')} for r in sc1]
    # ---- track N cross-check recount
    tn = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(TN)}
    out['trackN_crosscheck_recount'] = {k: dict(collections.Counter(tn[tuple(i)]['W'] for i in cls[k])) for k in ('I3', 'amb', 'larger')}
    out['trackN_amb'] = [{'idx': i, 'W': tn[tuple(i)]['W'], 'max_abs_support': tn[tuple(i)].get('max_abs_support')} for i in cls['amb']]

    ar = os.path.join(HERE, 'alive_recheck.json')
    if os.path.exists(ar):
        a = json.load(open(ar))
        out['alive_robust_recheck'] = {'n_first_pass_le_1e-9': a['n_first_pass_le_1e-9'], 'n_rechecked': a['n_rechecked'],
                                       'max_robust_maxdist_rechecked': a['max_robust']}
    out['verdict'] = {
        'claim': 'C4', 'refuted': False, 'overstated': True,
        'summary': ('131 larger / 10 equal / 2 ambiguous split reproduced; extents 0.0325-0.1558 reproduced to ~1e-8 '
                    'by own cutting planes, by full-W Clarabel primal+dual bracket (<=1.1e-6 wide) and by SCS for 12 orbits; '
                    '121/131 have an interior point of W (margin >= 0.0025), 10/131 have lower-dimensional W; '
                    'witness points verified on all 2187 words (<= 2.5e-8); Schmidt conditions hold. 10 W={I/3}: dual bounds '
                    '<= 2.4e-8 in all 16 directions. The 2 ambiguous orbits do NOT have extents ~1.5e-5: dual bounds give '
                    'support <= 3.3e-7 and <= 5.1e-7 in all 16 directions; computed extent shrinks ~tol^0.5 with solver '
                    'tolerance (tangential contact; first-order tangent-cone SOCP fails numerically exactly in those directions). '
                    'Most likely W={I/3}, formally undecided.')}
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1)[:6000])


if __name__ == '__main__':
    main()
