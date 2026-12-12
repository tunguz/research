#!/usr/bin/env python3
"""Aggregate the verifier's outputs into results.json (claim M1/C2, lens: independent re-check)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    cw = load('check_witnesses.json')
    witnesses = []
    for fn, d in cw.items():
        for k, w in enumerate(d['witnesses']):
            if 'closure' not in w:
                continue
            witnesses.append({
                'file': fn, 'witness': k, 'P': d['P'], 'B': d['B'], 'groups': w['n_groups'],
                'groups_le_B': w['groups_le_B'], 'rules123_violations': len(w['rules123_model']),
                'uncovered_words_cover_edges': w['coverage_cover_edges']['uncovered'],
                'uncovered_words_model_edges': w['coverage_model_edges']['uncovered'],
                'lex_generators_violated': w['lex_model']['violated'],
                'own_unbounded_closure_contradiction': {kk: (vv['contradiction']['rule'] if vv['contradiction'] else None)
                                                        for kk, vv in w['closure'].items()}})
    exp4 = load('expansion_probe_W4_d1.json')
    exp6 = load('expansion_probe_W6_d2.json')
    cof = load('cofactor_probe_W4_d1.json')

    def short(res):
        if res is None:
            return None
        return [{'file': r['file'], 'witness': r['witness'], 'graph': r['graph'],
                 'distinct': r.get('distinct', True), 'refuted': r['refuted'],
                 'open_disjunctions_at_fixpoint': r.get('n_open_disjunctions'),
                 'reason': r.get('reason')} for r in res['results']]
    out = {
        'claim': 'M1/C2',
        'lens': 'independent re-implementation',
        'labels': {
            'witness_validity': 'exact (combinatorial check by own standard-library code)',
            'closure_consistency': 'exact (own power-unbounded closure; fixpoint computation)',
            'expansion_refutation_of_P5B8_d_witness1': 'exact (hand-checked derivation; two independent closures agree)',
            'realize_probe': 'numerical context only'},
        'calibration': {'closure': load('test_closure.json'), 'expansion': load('test_expansion.json'),
                        'rule_strength_on_B1_algebraic_cores': load('cofactor_strength.json')},
        'witness_checks': witnesses,
        'b1_closure_reproduction': load('b1_reproduce.json'),
        'expansion_probe_W4_depth1': short(exp4),
        'expansion_probe_W6_depth2': short(exp6),
        'expansion_plus_cofactor_probe_W4_depth1': short(cof),
        'expansion_refutation_trace': load('trace_refutation.json'),
        'realize_probe': load('realize_probe.json'),
        'verdict': {
            'refuted': False, 'overstated': True,
            'confirmed': [
                'all 7 distinct-ray witnesses (5x3 x2, 5x8 x2, 6x7, 7x6) are valid: <= B steered-basis Bob settings, '
                'rules 1-3 hold, every word covered (Bob-vector semantics), lex-leader conditions hold',
                'the metric-power closure finds no contradiction on any witness cover or model graph, with or without '
                'distinct rays, at ANY power (own unbounded closure) and at power limits 4 and 8 (B1 engine)',
                '5x3 SAT implies 5xB SAT for all B >= 3 (closure and lex do not depend on B)',
                'sat_witness_P5B8.json covers are refuted by the closure only with distinct rays'],
            'overstated': [
                'Every remaining obstruction is NOT non-combinatorial in the zero-pattern sense: witness 1 of '
                'sat_witness_P5B8_d.json is refuted by one application of the expansion identity '
                '(0,1)^*(3,2) = sum_i [(0,1)^*K^2(2,i)][(2,i)^*K^-1(3,2)] plus a two-way case split, every step '
                'within power 4 (the optional expand schema of closure_enc.py, unused by sat_witness.py); '
                'the same rule also refutes B1 algebraic cores P4_core019 and P5_core006',
                'the 5x3 witnesses, 5x8 witness 0, 6x7 and 7x6 witnesses satisfy closure + expansion (|exp| <= 6) + '
                'cofactor rules (|exp| <= 4): no open disjunction at the closure fixpoint, so these zero-pattern '
                'rules cannot settle 5xB (B >= 3), 6x7, 7x6 either']}}
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print('wrote results.json')


if __name__ == '__main__':
    main()
