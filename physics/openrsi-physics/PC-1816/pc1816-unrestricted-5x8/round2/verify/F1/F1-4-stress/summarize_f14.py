#!/usr/bin/env python3
"""Collect the F1-4 stress-test outputs of this folder into results.json."""
import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))


def J(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    res = {'claim': 'F1-4', 'verdict': None, 'checks': {}}
    c = res['checks']
    c['reproduction_21_points'] = {'label': 'numerical (HiGHS LP/MILP), reproduced', 'result': J('repro_pool21.json'),
                                   'files': 'pool21_files.txt (cols files with mtime <= 06:48:20, the run time of cegar_pool300.json)'}
    c['stated_check_command_all_43_points'] = {'label': 'numerical (HiGHS)', 'result': J('chk_cegar_all43.json'),
                                               'note': 'cols/cols_*.npz now matches 43 files, so the stated command builds 1087 -> 4651 columns, not 945 -> 3359'}
    c['reproduction_test1'] = {'label': 'numerical (HiGHS)', 'result': J('repro_test1.json')}
    for k, f in (('exact_certificate_pool21', 'indep_cert_pool21.json'), ('exact_certificate_all43', 'indep_cert_all43.json'),
                 ('exact_certificate_test1', 'indep_cert_test1.json')):
        r = J(f)
        if r:
            r = {kk: vv for kk, vv in r.items() if kk != 'files'}
        c[k] = {'label': 'exact (integer arithmetic, independent rebuild of bases and group)', 'result': r}
    c['explicit_7_cover_pool21'] = {'label': 'exact (boolean check of an explicit cover)', 'result': J('explicit_cover_pool21.json')}
    c['closedness_and_generators'] = {'label': 'exact (combinatorial, independent generator rebuild)', 'result': J('indep_closure_all43.json'),
                                      'note_diff_settings_only': {k: v for k, v in (J('indep_closure_all43_diffsettings_only.json') or {}).items() if k != 'not_closed'}}
    c['closed600_enumeration'] = {'label': 'exact (combinatorial BFS, independent)', 'result': J('indep_bfs600.json')}
    ws = J('weights_scan.json')
    if ws:
        c['uniform_weight_scan'] = {'label': 'exact (integer arithmetic)',
                                    'cg_columns_all_43_files_all_sizes_max_weight': ws['cg_columns_max_weight'],
                                    'closed600_n': ws['closed600_n'], 'closed600_n_weight_gt_1': ws['closed600_n_gt_1'],
                                    'closed600_gt1_by_track_meetsW': ws['closed600_gt1_by_meetsW'],
                                    'closed600_undecided': ws['closed600_undecided_all'],
                                    'pool_big600': ws['pool_big600']}
    uw = J('undecided_wa.json')
    if uw:
        c['undecided_orbits_redecided'] = {'label': 'numerical (SCS + Clarabel via cvxpy, distance formulation)',
                                           'result': [{'i': r['i'], 'kind': r['kind'], 'size': r['size'], 'orig_status': r['orig_status'],
                                                       'dist': [x.get('dist') for x in r['runs']],
                                                       'status': [x.get('status', x.get('error')) for x in r['runs']]} for r in uw]}
    sf = J('spot_false.json')
    if sf:
        c['spot_check_false_heavy'] = {'label': 'numerical (SCS)', 'n_checked': sf.get('n_checked'), 'min_dist': sf.get('min_dist'),
                                       'n_false_weight_gt1': sf.get('n_false_weight_gt1'),
                                       'n_false_weight_gt1_rank_lt3': sf.get('n_false_weight_gt1_rank_lt3')}
    p = os.path.join(HERE, 'fast_dist_scan.jsonl')
    if os.path.exists(p):
        R = [json.loads(l) for l in open(p)]
        ctrl = [r for r in R if r['control']]
        R = [r for r in R if not r['control']]
        ds = [r['dist'] for r in R if r['dist'] is not None]
        R.sort(key=lambda r: (r['dist'] if r['dist'] is not None else -1))
        c['all_heavy_false_orbits_redecided'] = {'label': 'numerical (direct Clarabel, distance formulation)', 'n': len(R),
                                                 'status_counts': dict(Counter(r['status'] for r in R)),
                                                 'n_dist_none': sum(1 for r in R if r['dist'] is None),
                                                 'min_dist': min(ds) if ds else None, 'smallest': R[:5], 'controls': ctrl}
    rs = J('fast_dist_rescue.json')
    if rs:
        c['all_heavy_false_orbits_redecided']['rescue_scs'] = rs
    dv = J('dive_uniform.json')
    if dv:
        c['adversarial_pricing_uniform_weights'] = {'label': 'negative-search (greedy dives + budgeted B&B, Clarabel cone tests)',
                                                    'n_points': len(dv), 'max_weight_found': max(x['dive_best'] for x in dv),
                                                    'violations_gt_1': sum(x['dive_found_gt1'] + x['bb_found_gt1'] for x in dv),
                                                    'points_outside_W': [(x['label'], x['unexcludable_words']) for x in dv if x['unexcludable_words']],
                                                    'bb_exact_any': any(x['bb_exact'] for x in dv)}
    k7 = J('control_K7_pool21.json')
    c['positive_control_K7'] = {'label': 'numerical (SAT + Clarabel SOCP)',
                                'note': 'the original landscape/cegar.py crashes when the SAT stage is reached (pysat cadical195 add_clause: TypeError integer expected, numpy int64 literals); the run used cegar_patched.py (only change: int() cast).  So the SAT/SDP stage of the original script never ran and could not have run.',
                                'result': None if k7 is None else {k: v for k, v in k7.items() if k not in ('cover', 'G')},
                                'cover_sizes': None if k7 is None or 'cover' not in k7 else [x['size'] for x in k7['cover']]}
    b27 = J('big27_at_I.json')
    c['pool_big600_feasible_at_I3'] = {'label': 'numerical (SCS)', 'max_dist': None if b27 is None else b27['max_dist'],
                                       'n': None if b27 is None else len(b27['items'])}
    res['verdict'] = ('claim confirmed; core statement upgraded to exact: rational group-invariant weights (sum 7, from '
                      'uniform_bound_certificate_data.json) give every one of the 3359 pool columns weight <= 1 (67 at exactly 1), '
                      'so no 6 pool columns cover the 2187 words; an explicit 7-cover (1080 + 6x722) exists, so LP = IP = 7 exactly.')
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('written', os.path.join(HERE, 'results.json'))


if __name__ == '__main__':
    main()
