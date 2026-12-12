#!/usr/bin/env python3
"""Collect the K1 logic-audit outputs into results.json (machine-readable summary)."""
import json, os
H = os.path.dirname(os.path.abspath(__file__))
def load(p):
    try:
        return json.load(open(os.path.join(H, p)))
    except Exception as e:
        return {'missing': str(e)}
sym = load('results/k1_symbolic.json')
n13 = load('results/k1_numeric_n1n3.json')
n2 = load('results/k1_numeric_n2.json')
diag = load('results/k1_bathtub_diag.json')
tb = load('track_copy/results/bounds.json')
out = {
 'claim': 'K1 (exact): s1(2s1+s3) < k(s1-s2+s3)(s1+s2+s3) for k=|X| and k=|Y|; with (i) s3/s1 > 2/(4k-1)',
 'verdict': {'refuted': False, 'overstated': False, 'confidence': 'high'},
 'proof_audit_by_hand': [
  'Frame representation u=D^1/2 conj(alpha), v=D^1/2 beta, sum = D, p >= |v^dag u|^2: correct',
  'Step 1 averaging: sum|e^dag v_i|^2 = (S+Delta n_z)/2, sum|v_i|^2 = T -> max r >= a(n): correct',
  'Step 2 two-vector lemma (c + d > 1): correct',
  'Step 3 bathtub via Archimedes + layer cake, and its equality case (B = band/zone/cap a.e.): correct',
  'Step 4 slacks: r_i <= theta iff n.h_i <= 2theta(1+t_i)-1; sum p_i d_i = 2theta(S+sum q) - S - Delta n_z <= 2s3-2Delta n_z (theta>=0): correct',
  'Step 4d: beta_i = Delta(1+t_i)/T, kappa_i >= 1+beta_i h_iz, sum p_i kappa_i >= S - Delta(s3-Delta)/T (uses sum q_i h_iz >= -s3): correct',
  'Sphere bound: int_B n_z >= A^2/4pi - A gives mu_S <= 2(s3+Delta)/Q, Q = 2s1(2s1+s3)/T: correct',
  'Step 5 union bound over the k inputs of one party, other party at automatic threshold a(n): correct; other party input count never enters',
  'Step 6 strictness: Delta>0 -> all bad sets the same south cap; Delta=0 -> zones with tau_+-, >= s3/T > 0 contain a great circle in their interior -> pairwise overlap; needs k_P >= 2 (true for any PT game): correct',
  'Infimum: F(Delta,y) increasing on [0,y] (y<=1), F(y,y) = 2ky-(2+y)/2, root 2/(4k-1), s2>=s3 at the vertex: correct; not attained (strict inequalities)',
  'Mixed states: applies to s_i = sqrt(eig rho_A) (or rho_B) via purification, Bob (or Alice) measuring POVM x identity: fine',
 ],
 'minor_wording_notes': [
  's1 < 2k s3 follows from T5 only together with (i) (or directly from rule 4b/T6); it is a valid necessary condition either way',
  'minimal g3 at Tr G = 1 is an infimum 2/327 ~ 6.116e-3 (not attained), round one 1/1353 ~ 7.39e-4 (attained)',
  'track evidence numbers (40 pdF cases, min Born 5.2e-4) come from the FULL test_bounds run; the suggested quick run gives 10 cases (min Born 5.8e-9 > 0), all succeed',
 ],
 'symbolic_checks_track_rerun': 'all symbolic checks passed: 33 (copy run in track_copy/, log logs/symbolic_checks_rerun.log)',
 'symbolic_checks_independent': {k: v for k, v in sym.items() if k != 'S8_table'},
 'shape_table_independent': sym.get('S8_table'),
 'track_quick_rerun': {'C_multi_input': tb.get('C_multi_input'), 'B_max_exact_ratio_per_rule': tb.get('B_max_exact_ratio_per_rule'),
                       'A_random_pdF': (tb.get('A_random') or {}).get('pdF'), 'seconds': tb.get('seconds')},
 'N1_proof_steps': n13.get('N1_proof_steps'),
 'N1_bathtub_diag': diag,
 'N3_end_to_end': n13.get('N3_end_to_end'),
 'N2_adversarial_single_input_pdF': n2.get('N2_adversarial'),
 'N2_max_best_exact_ratio': n2.get('N2_max_best_exact_ratio'),
 'integrator_check': n13.get('integrator_check'),
 'labels': {'proof_audit': 'exact (hand re-derivation) + sympy identities', 'N1,N2,N3,diag': 'numerical', 'N2': 'negative-search (no frame above the bound in the stated family)'},
 'caps': 'N2: rank-one POVMs with N in {3,4,6} outcomes, 4 random + seeded starts per N (12 starts) per spectrum, Powell maxfev 2500 x 3 smoothing stages, 6000-point grid objective, exact latitude-slice evaluation (40000 / 400000 slices); N1: 160 random frames on a 400k grid; N3: 120 games, |X| 2..8, |Y| 2..11, slack 1e-3..0.1, Delta in [0,0.12]',
}
json.dump(out, open(os.path.join(H, 'results.json'), 'w'), indent=1, default=str)
print('written results.json; N2 spectra done:', len(n2.get('N2_adversarial') or []))
