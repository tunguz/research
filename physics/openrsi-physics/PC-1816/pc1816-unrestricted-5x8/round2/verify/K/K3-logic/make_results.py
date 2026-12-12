#!/usr/bin/env python3
"""Assemble results.json for the adversarial verification of claim K3 (track K, round 2)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
L = lambda f: json.load(open(os.path.join(HERE, f)))

sym = L('indep_symbolic.json')
num = L('indep_numeric.json')
cp2 = L('cp2_strategy.json')
cr = L('combined_and_robustness.json')
partD = L('repro/results/partD_repro.json')
symrep = L('repro/results/symbolic_checks.json')
orig = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/state/constant/results/bounds.json'))

n1_ok = all((r['uncovered'] == (r['x_over_threshold'] < 1)) and abs(r['best_min_margin'] - r['predicted']) < 1e-9
            for r in num['N1_topblock'])
partD_identical = [dict((k, v) for k, v in a.items()) for a in partD['D_meridian_coverings']] == \
                  [dict((k, v) for k, v in b.items()) for b in orig['D_meridian_coverings']]

res = {
    'claim': 'K3 (track K, round 2): limits of the common-ray method at s1 = s2 (frames E\', symmetric E\' / E coverings)',
    'verdict': {'refuted': False, 'overstated': True, 'confidence': 'high'},
    'summary': [
        "(a) exact: E' resolves diag(s,s,s3); at the common asymF/pdF threshold (s+s3)/(2s+s3) its bad set is the band "
        "-s3(3s+2s3)/(s(2s+s3)) <= n_z <= s3/(2s+s3), sphere measure exactly s3/s = (s1-s2+s3)/s1, PROVIDED s3/s <= (sqrt5-1)/2 "
        "(band inside [-1,1]); beyond that E' is truncated and not extremal, but the symmetric E' attains s3/s for all s3 <= s. "
        "Hence the union bound over k inputs stops at s3/s1 <= 1/k at s1 = s2 (for any test measure, by SU(2) averaging, not only the uniform one).",
        "(b) exact: rotated symmetric E' copies have top-block bad sets {|n.u_j| <= s3/s} (asym) and {|n.u_j| <= s3/(2s)} (threshold 1/2); "
        "max_n min_j |n.u_j| = sin(pi/2k) (attained at the equator point at azimuth pi/2 + pi/2k), so the k copies cover S^2 iff "
        "s3/s1 >= sin(pi/2k) and m copies cover H (and S^2, by z-reflection symmetry) iff s3/s1 >= 2 sin(pi/2m).",
        "Scope (the overstatement): the final sentence 'no common-ray argument with these thresholds can exclude those spectra' holds for "
        "TOP-BLOCK common rays e(n) = (c(n),0) only (the track's Step 1). The two-vector lemma and the averaging step hold verbatim for any unit "
        "e in C^3 (threshold 1/2 for all inputs, or 1 - a(e) for party P with a(e) = e^dag D e / T automatic for the other party). "
        "Common rays with a nonzero third component defeat every blocking configuration of the claim by wide margins (numerical, 56/56 cases, "
        "up to 1.5x the covering threshold), and give explicit perfect deterministic strategies inside the quantum support for 3x3, 5x8, 4x11 "
        "and 6x7 configurations in which every top-block variant fails. The track itself lists CP^2 rays as not attempted.",
        "Reading caveat: the limits are per rule. One configuration defeating every top-block variant at once needs more: for 5x8 the "
        "midpoint construction needs s3/s1 >= 2 sin(pi/20) = 0.3129 > sin(pi/10) = 0.3090 (numerical check R2).",
    ],
    'labels': {
        'indep_symbolic': 'exact (sympy, overlaps computed directly from the frame vectors; independent of the track code)',
        'covering_lemma': 'exact (elementary spacing argument + exact worst-point evaluation k=1..24) and numerical (optimisation matches closed form)',
        'cp2_scope_probe': 'numerical (floating-point optimisation; witnesses re-evaluated, robust to rounding e to 3 decimals; Born probabilities >= 0.0096)',
        'combined_reading': 'numerical (dense equator scans; worst points of horizontal-axis zones lie on the equator)',
    },
    'reproduction_of_track_evidence': {
        'symbolic_checks_py_rerun_in_copy': {'n_ok': len([k for k in symrep if k != 'P9_table']),
                                            'P7_present': [k for k in symrep if k.startswith('P7')]},
        'test_bounds_partD_rerun_in_copy': {'identical_to_track_bounds_json': partD_identical,
                                            'cases': len(partD['D_meridian_coverings'])},
        'note': "Scripts were copied unchanged (sha1 verified) into repro/ and run there, so the track folder was not modified. "
                "P7 hard-codes the overlap formulas and checks band-inside only at s3/s = 1/2; it does not check the symmetric/rotated "
                "copies used in (b) (only test_bounds part D does, on grids: 200k hemisphere points for symH, 400k sphere points for asymF).",
    },
    'independent_symbolic': {'n_ok': len(sym), 'checks': sym},
    'independent_numeric_N1_topblock': {'cases': len(num['N1_topblock']), 'all_match_closed_form_1e-9': n1_ok,
                                         'closed_form': 'max_n min_j margin = s(sin(pi/2k) - x)/(2s+x) (asym), s(sin(pi/2m) - x/2)/(2s+x) (threshold 1/2), s=1'},
    'cp2_scope_probe_N2': [dict(rule=r['rule'], copies=r['copies'], x=r['x'], x_over_threshold=r['x_over_threshold'],
                                cp2_min_margin=r['best_min_margin_cp2'], t=r['witness']['t'])
                           for r in num['N2_cp2']],
    'cp2_strategy_certificates': [dict(shape='%dx%d' % (r['nX'], r['nY']), x=r['x'],
                                       topblock=dict((k, v) for k, v in r.items() if k.startswith('topblock')),
                                       cp2=dict((n, dict(min_margin=c['min_margin'], third_component_weight=c['third_component_weight'],
                                                         min_born_selected_pairs=c.get('min_born_selected_pairs'),
                                                         perfect_classical_in_support=c.get('perfect_classical_in_support')))
                                                for n, c in r['cp2'].items()))
                                  for r in cp2],
    'robustness_R1': cr['R1'],
    'combined_reading_R2': cr['R2'],
    'minor_issues': [
        "E' attains the bound only for s3/s1 <= (sqrt5-1)/2 ~ 0.618 (irrelevant for s3/s1 <= 1/k, k >= 2).",
        "The m copies of 'symmetric E' have one-input hemisphere measure s3/(2 s1), half the symH bound: a covering device, not one-input extremal (the claim does not say otherwise).",
        "The hemisphere covering implies the S^2 covering only through the z-reflection symmetry of horizontal-axis zones (needed if n ranges over S^2); true but unstated.",
        "Evidence text says '400k-point grids'; the symH cases use the 200k-point hemisphere grid.",
        "At s1 = s2 the union-bound limit 1/k holds for every test measure (average any measure over SU(2) rotations of the frame), so 'uniform' is not a restriction.",
    ],
    'files': sorted(os.path.join(HERE, f) for f in os.listdir(HERE) if f.endswith(('.py', '.json'))) +
             sorted(os.path.join(HERE, 'logs', f) for f in os.listdir(os.path.join(HERE, 'logs'))) +
             sorted(os.path.join(HERE, 'repro', 'results', f) for f in os.listdir(os.path.join(HERE, 'repro', 'results'))),
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
print('written results.json; N1 ok', n1_ok, 'partD identical', partD_identical)
