#!/usr/bin/env python3
"""Compose results.json for verifier C6-stress from the machine-readable outputs in this folder."""
import json
import os

H = os.path.dirname(os.path.abspath(__file__))


def J(fn, default=None):
    p = os.path.join(H, fn)
    return json.load(open(p)) if os.path.exists(p) else default


def last_json_line(fn):
    p = os.path.join(H, fn)
    if not os.path.exists(p):
        return None
    for line in reversed(open(p).read().splitlines()):
        line = line.strip()
        if line.startswith('{') and 'checked' in line:
            return json.loads(line)
    return None


def main():
    ir = J('indep_real_results.json', {})
    cands = ir.get('candidates', [])
    untested = [c for c in cands if c.get('track_res2') is None]
    tested = [c for c in cands if c.get('track_res2') is not None]
    cc = J('core_consistency.json', {})
    out = {
        'verifier': 'C6-stress (adversarial, M2 claim C6)',
        'claim': 'C6: extended (coincident-ray) 5x8 not settled; exact split c=0 (M1) vs >=1 coincidence '
                 '(WLOG c((0,0),(1,0)) + stabiliser lex-leader); 1353 SAT models, 1093 exact cores (955 with a '
                 'coincidence); 260 closure-irrefutable candidates, none of 246 tested numerically realizable; '
                 '23/60 algebraic certificates; loop not converged',
        'checks': {
            'branch_certificates_recheck': {'label': 'exact (standalone checker re-run)',
                                            'result': last_json_line('recheck_branch_certs.log')},
            'open_attack_certificates_recheck': {'label': 'exact (check_coinc.py + B1 algebraic checker)',
                                                 'result': last_json_line('recheck_open_attack_certs.log')},
            'invariance_and_stabilizer': {'label': 'exact (syntactic, own script)', 'result': J('invariance_check.json')},
            'resume_loop': {'label': 'negative-search (copy of the final state, 101 s, own folder)',
                            'new_sat_models': 10, 'new_exact_cores': 5, 'new_provisional': 5,
                            'new_provisional_res2': [1.66e-06, 1.66e-06, 1.04e-06, 0.528, 1.25e-06],
                            'numerically_realizable': 0,
                            'cert_recheck_including_new': last_json_line('resume/check_resume_certs.log')},
            'independent_realizability': {
                'label': 'numerical (own LM/trf solver, box |s|<=7 reachable, analytic Jacobian)',
                'starts_per_candidate': ir.get('starts'), 'controls': ir.get('controls'),
                'untested_by_track_run': len(untested),
                'untested_min_res2': min((c['res2'] for c in untested), default=None),
                'untested_realizable': sum(1 for c in untested if c['res2'] < 1e-20),
                'tested_rerun': len(tested),
                'tested_min_res2': min((c['res2'] for c in tested), default=None),
                'tested_realizable': sum(1 for c in tested if c['res2'] < 1e-20),
                'all_at_bound_or_large': all(c.get('at_bound') or c['res2'] > 1e-3 for c in cands),
                'stopped': ir.get('stopped'), 'elapsed': ir.get('elapsed')},
            'deep_probe_open4': {'label': 'numerical', 'result': J('deep_probe.json')},
            'creal2_positive_control': {'label': 'numerical', 'result': J('creal2_control.json')},
            'core_consistency': {'label': 'numerical consistency of exact cores (sample stopped early by me after 7 cores)',
                                 'rows': [{k: r[k] for k in ('core', 'E', 'C', 'res2', 'at_bound', 's')} for r in cc.get('rows', [])]},
            'core_557_771_probe': {'label': 'numerical', 'result': J('core_admissible.json'),
                                   'note': 'core 557 certificate verified step by step by hand (valid); tiny residuals are '
                                           'positive minima of an exactly unrealizable configuration'},
            'second_independent_checker': {'label': 'exact (my_cert_check.py, written from scratch)',
                                           'log': open(os.path.join(H, 'my_cert_check.log')).read().splitlines()},
            'admissible_probe_open': {'label': 'numerical (admissible region only: eigenvalue ratio of G <= 676)',
                                      'result': J('adm_probe.json')},
            'track_creal2_on_14_untested': {'label': 'numerical (track tool, 12 starts, SMAX 7)', 'result': J('creal2_untested.json')},
            'closure_recheck': {'label': 'exact engine re-run (track code, read-only)', 'result': J('closure_recheck.json')},
            'algebraic_cert_premises_subset_of_candidates': '23/23 (indices stable between snapshot and final state)',
            'c0_restriction_equals_graph_sat': 'code reading: with all c = 0 every s, sz, zz is forced false, '
                                               'same-setting T3 triples are forced off, and the remaining clause families '
                                               '(C4, R2, hexagon, g2/g3 validity, served, coverage incl. tri_extra, '
                                               'cardinality) coincide with nonmax/graph_sat.build(P,B,None,True,False)',
        },
        'discrepancies': [
            'wall time of the branch loop: about 87 min cumulative over 5 segments (351+187+26+273+4381 s), '
            'not about 75 min; the last segment alone (995 of the 1353 models) took 73 min',
            'loop-cost figures (12,541 lazy rounds, 941 s embedding, 368 s SAT) are the LAST segment only '
            '(stats are reset at every restart); cumulative lazy rounds about 22,700',
            'smax_probe: 2 of its 8 rows are not monotone in SMAX and the numerical-core residuals are already '
            '1e-11..1e-12 at SMAX 5-7, so that probe is weak evidence for the degenerate-limit reading of the '
            'numerical cores (the full candidates do show a clean law, see deep_probe_open4)',
        ],
    }
    json.dump(out, open(os.path.join(H, 'results.json'), 'w'), indent=1)
    print(json.dumps(out['checks']['independent_realizability'], indent=1)[:2000])


if __name__ == '__main__':
    main()
