#!/usr/bin/env python3
"""Collect the C5 stress-test outputs into results.json (machine-readable)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TR = os.path.join(ROOT, 'round2', 'e57', 'seven', 'results')


def load_jsonl(p):
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def main():
    track = {tuple(r['idx']): r for r in load_jsonl(os.path.join(TR, 'reexam.jsonl')) + load_jsonl(os.path.join(TR, 'reexam_r1alive.jsonl'))}
    rep = {tuple(r['idx']): r for r in load_jsonl(os.path.join(HERE, 'rx_reexam.jsonl')) + load_jsonl(os.path.join(HERE, 'rx_r1alive.jsonl'))}
    repro = []
    for k, r in rep.items():
        t = track[k]
        cr, sc = r.get('converged_run') or {}, r.get('scs_check') or {}
        repro.append({'idx': list(k), 'track_lb': t['converged_run']['lb'], 'repro_lb': cr.get('lb'),
                      'repro_status': cr.get('status'), 'repro_lp': cr.get('restricted_lp'),
                      'repro_lb_scs': sc.get('lb_scs'), 'repro_U_scs': sc.get('U_scs'),
                      'repro_U_clarabel': sc.get('U_clarabel'), 'repro_scs_exact': sc.get('exact'),
                      'match': (cr.get('status') == 'converged' and abs(cr.get('lb', -1) - t['converged_run']['lb']) < 1e-6
                                and abs((sc.get('lb_scs') or -1) - t['converged_run']['lb']) < 1e-6),
                      'err': r.get('err')})
    ind = json.load(open(os.path.join(HERE, 'indep_lb_track_mu_v2.json'))) if os.path.exists(os.path.join(HERE, 'indep_lb_track_mu_v2.json')) else []
    ind1 = json.load(open(os.path.join(HERE, 'indep_lb_track_mu.json'))) if os.path.exists(os.path.join(HERE, 'indep_lb_track_mu.json')) else []
    diag = json.load(open(os.path.join(HERE, 'diag_pair_129_992.json'))) if os.path.exists(os.path.join(HERE, 'diag_pair_129_992.json')) else {}
    neg = json.load(open(os.path.join(HERE, 'negctrl_indep.json'))) if os.path.exists(os.path.join(HERE, 'negctrl_indep.json')) else {}
    ub = []
    for fn in ('ub_check.json', 'ub_check2.json'):
        if os.path.exists(os.path.join(HERE, fn)):
            ub += json.load(open(os.path.join(HERE, fn)))
    ubs = {'n': len(ub),
           'n_e57': sum(1 for r in ub if r['target'].startswith('e57')),
           'all_converged': all(r['cg_status'] == 'converged' for r in ub),
           'all_primal_equal_lb': all(abs(r['primal_value'] - r['cg_lb']) < 1e-6 for r in ub),
           'all_used_cols_verified': all(r['used_cols_verified'] == r['n_used_cols'] for r in ub),
           'all_indep_dual_certified': all((r['indep_dual'] or {}).get('U_le_1_certified') for r in ub),
           'max_resid': max(r['max_resid'] for r in ub) if ub else None,
           'max_overlap': max(r['max_overlap'] for r in ub) if ub else None,
           'values': {r['target']: r['cg_lb'] for r in ub}}
    track_vals = {('e57:' + ','.join(map(str, k))): v['converged_run']['lb'] for k, v in track.items()}
    ubs['e57_values_match_track'] = all(abs(ubs['values'][t] - track_vals[t]) < 1e-9 for t in ubs['values'] if t in track_vals)
    dead9 = {}
    if os.path.exists(os.path.join(HERE, 'verify_dead_exact_copy_out.json')):
        dead9 = json.load(open(os.path.join(HERE, 'verify_dead_exact_copy_out.json')))
    out = {
        'claim': 'C5 (track E2): re-examination of near-threshold Farley bounds',
        'label': 'numerical verification (floating-point SDP/LP); dual certificates re-checked by numpy eigenvalues',
        'track_records': len(track),
        'track_values_range': [min(r['converged_run']['lb'] for r in track.values()), max(r['converged_run']['lb'] for r in track.values())],
        'track_all_converged': all(r['converged_run']['status'] == 'converged' for r in track.values()),
        'reproduction': {'n': len(repro), 'n_match': sum(1 for x in repro if x['match']), 'records': repro},
        'independent_dual_check': {'n': len(ind), 'n_U_le_1_certified': sum(1 for x in ind if x['U_le_1_certified']),
                                   'n_singletons_certified_unexcludable': sum(x['singletons_certified_infeasible'] for x in ind),
                                   'records': ind},
        'independent_dual_check_first_run': {
            'n': len(ind1), 'n_U_le_1_certified': sum(1 for x in ind1 if x['U_le_1_certified']),
            'not_certified': [[x['idx'], x['heavy_uncertified_set']] for x in ind1 if not x['U_le_1_certified']],
            'explanation': 'first run used only Clarabel with box constraints listed first; for orbit [1,2,10,11,13,17,20] pair (129, 992) Clarabel returned no usable H. diag_pair.py shows the pair is infeasible with a large margin (Frobenius distance of I to the cone 0.6594 with both Clarabel and SCS; dual optimum -0.690 (box) / -0.659 (Frobenius) with verified certificates). The v2 run (constraint order changed, SCS/Frobenius fallbacks) certified all 36 with no fallback needed.',
            'diag_pair': diag},
        'negative_controls': neg,
        'upper_bound_and_positive_controls_summary': ubs,
        'upper_bound_and_positive_controls': ub,
        'round1_near_threshold_dead9_exact_recheck': {'script': 'verify_dead_exact_copy2.py (copy of the track verifier, run on dead9_exact_subset.jsonl)', 'out': dead9},
        'count_check': {'claimed_converged_runs': 34, 'converged_runs_in_evidence': len(track),
                        'note': 'reexam.jsonl has 23 and reexam_r1alive.jsonl 13 records, all converged; results.json reexam_converged_and_scs lists 36'},
    }
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('reproduction', 'independent_dual_check', 'negative_controls', 'upper_bound_and_positive_controls', 'independent_dual_check_first_run')}, indent=1, default=str)[:6000])
    print('repro', out['reproduction']['n'], 'match', out['reproduction']['n_match'])
    print('indep', out['independent_dual_check']['n'], 'U<=1 certified', out['independent_dual_check']['n_U_le_1_certified'])


if __name__ == '__main__':
    main()
