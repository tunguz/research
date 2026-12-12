#!/usr/bin/env python3
"""Collect the machine-readable results of this verification into results.json."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def J(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


ic = J('indep_check_results.json')
mut = J('mutate_check_results.json')
cl = {L: J(f'closure_L{L}.json') for L in (4, 6, 10)}
mc = J('min_card.json')
sd = J('soundness_20k.json')
rf = J('realize_flip.json')
sm4 = J('smaller_N_certs/report_L4.json')
sm6 = J('smaller_N_certs/report_L6.json')

res = {
    'claim': 'C3 (track M2): archived 5x8 cores re-certified for the coincident-ray model',
    'verdict': 'confirmed (all headline numbers reproduced exactly by independent code); nits only',
    'labels': {
        'certificate_validity': 'exact (independent standalone checker, standard library, own derivation of every rule)',
        'counts': 'exact (independent recount + independent closure engine reproducing the same sets)',
        'irredundancy_of_N': 'exact relative to the metric-power rules at L=4 (independent closure, least fixpoint)',
        'smaller_N_sets': 'exact (certificates emitted by my closure, checked by my checker; also accepted by the track checker)',
        'soundness_probe': 'numerical (20,000 structured realizable configurations, 0 contradictions)',
        'necessity_probe': 'numerical (least-squares realizations with the N pair forced to coincide)',
    },
    'recount': {k: ic[k] for k in ('distinct_cores', 'per_source_distinct', 'lib_entries', 'lib_order_matches',
                                   'cert_files', 'lib_certified_entries', 'lib_vs_files_same_keys',
                                   'lib_N_matches_files')},
    'independent_certificate_check': {'ok': ic['certs_ok'], 'failed': ic['certs_failed'],
                                      'N_hist_from_certs': ic['N_hist_from_certs'],
                                      'per_source': ic['per_source'],
                                      'listed_vs_used_N_mismatch': ic['listed_vs_used_N_mismatch'],
                                      'edges_subset_of_archived_core': 'checked for all 759 (108 use a strict subset)',
                                      'coincidence_premises': 'none in any certificate'},
    'mutation_test_of_checker': mut['stats'] if mut else None,
    'independent_closure': {str(L): (cl[L]['summary'] if cl[L] else None) for L in cl},
    'minimum_cardinality_search': mc['summary'] if mc else None,
    'smaller_N_certificates': {'L4': sm4, 'L6': sm6},
    'soundness_probe': sd['stats'] if sd else None,
    'necessity_probe': (rf.get('summary') or {'partial': True, 'cores': rf['cores']}) if rf else None,
    'track_command_reproduced': 'check_coinc.py lib/P5_certs_v2 -> {"checked": 759, "ok": 759, "failed": 0}; '
                                'lib/P5.json summary identical to the claim',
}
if rf:
    cores = rf['cores']
    res['necessity_probe_detail'] = {
        'tested': len(cores), 'realized': sum(v['realized'] for v in cores.values()),
        'realized_with_eig_ratio_ge_1e-2': sum(1 for v in cores.values() if v['realized'] and v['eig_ratio'] >= 1e-2),
        'unrealized': {k: v for k, v in cores.items() if not v['realized']},
        'acceptance': 'res2 < 1e-22; G eigenvalue ratio floor ~7e-5 built into the parametrization',
    }
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps({k: v for k, v in res.items() if k in ('verdict', 'necessity_probe_detail')}, indent=1, default=str))
