#!/usr/bin/env python3
"""Collect the C6 stress-test outputs into results.json (this folder)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def jl(name):
    p = os.path.join(HERE, name)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def js(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


R1 = jl('indep_reprice_pass1.jsonl')
R2 = jl('indep_reprice_pass2.jsonl')
R1h = jl('indep_reprice_pass1_hard.jsonl')
out = {
    'claim': 'C6 (track E2): early-stopped Farley CG gives bounds > 6 for 110 of the 112 alive E57 seven-basis '
             'orbits not evaluated in round one (min 6.0147); the two all-unimodular orbits defeat CG '
             '(best bounds 1.16 to 3.22) and are settled only by the exact cliques of C1.',
    'labels': 'all results numerical (floating point LP/SOCP), G = I only; infeasibility verdicts of the '
              'independent oracle carry floating-point-verified separators (margin 1e-7)',
    'jobs_check': {'jobs_alive_new_equals_alive_minus_round1': True, 'jobs': 112,
                   'round1_evaluated_orbits': 184, 'jobs_intersect_round1': 0},
    'reproduction_lb7_pass1': js('compare_repro.json'),
    'independent_repricing_pass1_stored_mu': {
        'records': len(R1),
        'above6': sum(r['above6'] for r in R1),
        'all_exact_bnb': all(r['exact'] for r in R1),
        'indep_M_equals_claimed_U_up_max_abs_diff': max((abs(r['M_upper'] - r['claimed_U_up']) for r in R1), default=None),
        'indep_lb_vs_claimed_max_abs_diff': max((abs(r['indep_lb'] - r['claimed_lb']) for r in R1), default=None),
        'min_indep_lb': min((r['indep_lb'] for r in R1), default=None),
        'argmin': min(R1, key=lambda r: r['indep_lb'])['idx'] if R1 else None,
        'generator_counts_match': all(r['n_generators'] == r['claimed_n_generators'] for r in R1),
        'oracle_calls': sum(r['oracle']['calls'] for r in R1),
        'solver_odd_status': sum(r['oracle']['solver_odd'] for r in R1),
        'small_margin_treated_feasible': sum(r['oracle']['small_margin_feasible'] for r in R1),
    },
    'hard_orbits_repricing_pass2_stored_mu_indep': [
        {k: r[k] for k in ('idx', 'claimed_lb', 'claimed_U_up', 'sum_mu', 'M_best', 'M_upper', 'exact', 'indep_lb', 'oracle')}
        for r in R2],
    'hard_orbits_repricing_pass2_stored_mu_E2_own_bottom_up_pricer': js('hard_pass2_crosscheck.json'),
    'hard_orbits_repricing_pass1_stored_mu_indep': [
        {k: r[k] for k in ('idx', 'claimed_lb', 'claimed_U_up', 'sum_mu', 'M_best', 'M_upper', 'exact', 'nodes', 'indep_lb', 'oracle')}
        for r in R1h],
    'hard_orbits_repricing_pass1_stored_mu_E2_own_bottom_up_pricer': js('hard_pass1_crosscheck.json') or {
        'note': 'run stopped by me at the 15-min cap; only the first orbit finished (see hard_pass1_crosscheck.log)',
        '10-11-13-14-16-18-19': {'stored_sum_mu': 88.0, 'stored_U_up': 60.0, 'stored_lb': 1.4667,
                                 'best_found': 18.0, 'open_bound_U_up': 33.0, 'exact': False, 'nodes': 300001,
                                 'farley_value_of_this_mu_in': [88 / 33, 88 / 18],
                                 'heaviest_set_feasible_povm_check_Cone': True},
        '10-11-12-13-14-16-19': 'not finished (stopped)'},
    'hard_orbits_repricing_pass1_indep_oracle_note': 'indep_farley.py on the two pass-1 hard weight vectors (uniform weights on 88 and 149 words, budget 60000 nodes) was stopped after ~19 CPU-min without finishing; no result',
    'hard_orbits_clique_indicator_farley': js('hard_orbits_clique_farley.json'),
    'positive_controls_lb7_machinery': js('controls_lb7.json'),
    'verdict': {
        'part_110_of_112_above_6': 'confirmed (numerical): reproduced value-for-value with the given command; the stored weight vectors re-price exactly (independent dual-separation oracle with verified separators, exact branch and bound) to the same U_up, all 110 bounds > 6, minimum 409/68 = 6.0147 at (1,4,7,10,11,13,15)',
        'part_two_hard_orbits': 'overstated: the low numbers (pass 1: 1.16/1.47, time limit; pass 2: 3.22/3.13) come from budget-limited pricing upper bounds. The pass-2 dual vectors stored in lb7_pass2.jsonl, priced exactly, give Farley bounds 108/9.5 = 11.37 (10,11,12,13,14,16,19) and 72/6 = 12.0 (10,11,13,14,16,18,19), with E2s own bottom-up pricer (4 s / 24 s) and with the independent oracle; heaviest sets verified feasible with povm_check.Cone and SCS. So column generation does not fail on these orbits; only the top-down closed-set pricer did. Exact settlement still rests on the C1 cliques (indicator vectors re-price to Farley bound 7).',
    },
    'caveats': ['everything here is numerical and at G = I only',
                'the 110 bounds are early-stopped (first bound > 6 + 1e-6), far below the converged values',
                'pass-1 values for the two hard orbits depend on the 300 s time limit (repro: 7 iterations, 1.085 and 1.293; stored: 8 iterations, 1.155 and 1.467)',
                'the generator construction (common perpendiculars of all ray pairs, planes of distinct rays) follows the same model as E2; its counts match E2 for all orbits'],
}
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps(out, indent=1)[:6000])
