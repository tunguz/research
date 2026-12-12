#!/usr/bin/env python3
"""Aggregate all checks of claim F1-5 into results.json."""
import glob
import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def jl(path):
    out = []
    if os.path.exists(path):
        for l in open(path):
            l = l.strip()
            if l:
                out.append(json.loads(l))
    return out


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    res = {'claim': 'F1-5', 'label': 'numerical (SDP decisions are floating point; enumeration and counting are exact combinatorics)'}
    e = load('indep_enum_600.json')
    if e:
        res['independent_enumeration'] = {k: e[k] for k in ('config_matches_stdbasis_plus_diag(1,1,zeta^b)F', 'n_lines', 'n_generators',
                                                           'masks_equal_in_order_to_track', 'line_incidence_hist', 'n_closed_sets_total',
                                                           'group_order_monomial_36th_roots', 'group_preserves_generator_masks',
                                                           'n_orbits', 'compare', 'max_size')}
    res['reproduction'] = load('compare_repro.json')
    sel = {s['i']: s for s in json.load(open(os.path.join(HERE, 'sel.json')))}
    recs = {}
    for f in ('indep_wtest.jsonl', 'indep_wtest_p1.jsonl'):
        for r in jl(os.path.join(HERE, f)):
            recs[r['i']] = r
    groups = {}
    for i, r in recs.items():
        g = sel[i]['grp']
        groups.setdefault(g, []).append(r)
    summ = {}
    for g, rs in groups.items():
        dW = [r['dW'] for r in rs if r.get('dW') is not None]
        dI = [r['dI3'] for r in rs if r.get('dI3') is not None]
        summ[g] = {'n_tested': len(rs), 'n_selected': sum(1 for s in sel.values() if s['grp'] == g),
                   'dW_min': min(dW) if dW else None, 'dW_max': max(dW) if dW else None,
                   'dI3_min': min(dI) if dI else None, 'dI3_max': max(dI) if dI else None,
                   'n_dW_below_1e-6': sum(1 for x in dW if x < 1e-6),
                   'statuses': dict(Counter(r.get('stW') for r in rs)),
                   'all_closed': all(r.get('closed') for r in rs)}
        if g == 'meets':
            summ[g]['span_dims'] = sorted(r.get('span_dim') for r in rs)
            summ[g]['sizes'] = sorted((r['size'] for r in rs), reverse=True)
        if g in ('insufficient',):
            summ[g]['per_set'] = sorted([(r['size'], r['dW'], r['dI3']) for r in rs], reverse=True)
        if g == 'gt1080_rank<3':
            summ[g]['vec_ranks'] = dict(Counter(r.get('vec_rank') for r in rs))
    res['independent_distance_tests'] = summ
    sw = load('sweep_points.json')
    if sw:
        res['point_sweep'] = {'n_points': len(sw['points']), 'points': sw['points'], 'n_sets': sw['n_sets'],
                              'n_feasible_sets': len(sw['feasible_sets']),
                              'feasible_sizes': sorted((v['size'] for v in sw['feasible_sets'].values()), reverse=True),
                              'feasible_not_at_I3': sw['feasible_not_at_I3'],
                              'feasible_but_track_not_meeting': {k: (v['size'], v['track_status']) for k, v in sw['feasible_but_track_not_meeting'].items()}}
    gt = load('gen_types.json')
    if gt:
        meet = [s for s in gt['sets'] if s['track_meetsW'] or s['track_feasible_at_I']]
        res['generator_types'] = {'n_sets_checked': len(gt['sets']), 'n_meeting_or_feasible_at_I': len(meet),
                                  'all_meeting_sets_coordinate_plane_lines_only': all(s['all_coordinate_plane_lines'] for s in meet),
                                  'all_meeting_sets_only_e_trine_inc4': all(s['only_e_trine_inc4'] for s in meet),
                                  'meeting_sets': [(s['size'], s['gens']) for s in meet],
                                  'n_inc4': gt['n_inc4'], 'inc4_lines': gt['inc4_lines_normalised'],
                                  'surjective_count_check_1080': gt['surj_6_to_3_times2']}
    res['I3_in_W'] = load('check_I3_in_W.json')
    res['controls'] = load('controls.json')
    dpp = []
    for f in sorted(glob.glob(os.path.join(HERE, 'dpp_all_p*.jsonl'))):
        dpp += jl(f)
    if dpp:
        byi = {r['i']: r for r in dpp}
        track = {r['i']: r for r in jl(os.path.join(LAND, 'pool600_wtest.jsonl'))}
        zero = [r for r in byi.values() if r.get('dW') is not None and r['dW'] < 1e-6]
        small = sorted([(r['dW'], r['size'], r['vec_rank']) for r in byi.values() if r.get('dW') is not None and 1e-6 <= r['dW'] < 1e-2])
        res['dpp_full_pass'] = {
            'n_done': len(byi), 'n_total': 6533,
            'n_dW_below_1e-6': len(zero),
            'zero_sets': sorted([(r['size'], r['vec_rank'], str(track[r['i']].get('meetsW')), track[r['i']].get('status', track[r['i']].get('why', ''))) for r in zero], reverse=True),
            'n_dW_in_[1e-6,1e-2)': len(small), 'smallest_positive': small[:20],
            'min_dW_full_rank_nonmeeting': min((r['dW'] for r in byi.values() if r.get('dW') is not None and r['dW'] >= 1e-6 and r['vec_rank'] == 3), default=None),
            'disagreements_with_track': [(r['size'], r['dW'], track[r['i']].get('meetsW'), track[r['i']].get('status', track[r['i']].get('why', '')))
                                         for r in byi.values() if r.get('dW') is not None and ((r['dW'] < 1e-6) != bool(track[r['i']].get('meetsW') or track[r['i']].get('status') == 'AlmostSolved')) and r['vec_rank'] == 3],
            'statuses': dict(Counter(r.get('st') for r in byi.values())),
        }
    rc = jl(os.path.join(HERE, 'indep_wtest_recheck.jsonl'))
    if rc:
        res['recheck_dpp_inaccurate_and_small_gap'] = {
            'n': len(rc), 'dW_min': min(r['dW'] for r in rc), 'dW_max': max(r['dW'] for r in rc),
            'statuses': dict(Counter(r.get('stW') for r in rc)),
            'per_set': sorted([(r['size'], r['dW']) for r in rc], key=lambda x: x[1])}
    res['exact_1080'] = load('exact_1080.json')
    res['verdict'] = {
        'refuted': False, 'overstated': True,
        'confirmed': ['6533 orbits / 423807 closed sets (independent no-symmetry enumeration, own masks and group)',
                      'exact reproduction of closed_bfs + pool_wtest (0 decision differences)',
                      'exactly 27 orbits meet W_A (independent full pass over all 6533, own cvxpy formulation; agrees with the track on every full-rank set)',
                      'the 5 InsufficientProgress sets do NOT meet W_A (distance 0.21-0.38)',
                      'all 27 feasible at I/3 (dist <= 2.1e-10); I/3 in W (54 word orbits)',
                      'span dimensions 3-7',
                      'largest closed set meeting W_A (hence W) has 1080 words; exact POVM at I/3 and exact count'],
        'corrections': ['4 of the 27 sets (720, 636, 608, 608 words) have the Fourier-basis Alice ray (1,1,1)/sqrt3 (slot (1,0)) among their eligible lines: '
                        'not every set uses only coordinate-plane lines (big_analyze labels it L2/1 like e1/e2/e3)',
                        "'at any state' must read 'at any state in W': at product states G = v v^dagger a single trivial setting excludes up to 2059 words (1755, 1458, 1215 for other special lines)"],
    }
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print(json.dumps(res, indent=1, default=str)[:6000])


if __name__ == '__main__':
    main()
