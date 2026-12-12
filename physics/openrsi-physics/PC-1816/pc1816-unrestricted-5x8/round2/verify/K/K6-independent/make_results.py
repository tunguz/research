#!/usr/bin/env python3
"""Assemble results.json for the K6 verification (reads only files in this folder, plus the track script TEXT for
the static audit of its checks)."""
import glob
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'state', 'constant', 'symbolic_checks.py'))


def load(p):
    p = os.path.join(HERE, p)
    return json.load(open(p)) if os.path.exists(p) else None


sym = load('independent_symbolic.json')
setting = load('setting_check.json')
numer = [json.load(open(f)) for f in sorted(glob.glob(os.path.join(HERE, 'numeric_chain_*.json')))]
rerun = load('track_copy/results/symbolic_checks.json')

# static audit of the track script (read-only)
src = open(TRACK).read()
names = re.findall(r"ok\('([A-Za-z0-9_]+)'", src)
names += [m for m in re.findall(r"ok\('P6_bound_' \+ r", src)]
hard_true = re.findall(r"ok\('([A-Za-z0-9_]+)',\s*True", src)
n_track = len([k for k in (rerun or {}) if k != 'P9_table'])

coverage = [
    # step, item, track check, status in track, my result
    ('1', 'overlap identity |c^dag w|^2 = (|w|^2 + n.b(w))/2', 'P1_overlap_identity', 'covered'),
    ('1', 'e^dag D e = (S + Delta n_z)/2', 'P1_eDe', 'covered'),
    ('1', 'averaging: some outcome has r >= a(n)', '-', 'not checked (trivial weighted mean)'),
    ('2', 'two-vector lemma', 'P8_two_vector', 'partial: only ab-(1-a)(1-b) = a+b-1; decomposition/Cauchy-Schwarz by hand'),
    ('3', 'Archimedes', 'P2_archimedes', 'covered'),
    ('3', 'layer-cake integral', 'P3_layer_cake', 'covered'),
    ('3', 'equality band of the bathtub (general f)', 'P3_bottom_* (n_z cases only)', 'partial'),
    ('4', 'frame moments sum p = S, sum p h = Delta z, sum q = s3', '-', 'NOT checked (assumed when typing the budgets)'),
    ('4', 'r_i = (1+n.h)/(2(1+t)), r_i <= theta iff d_i >= 0', '-', 'NOT checked (used implicitly in P7)'),
    ('4', 'slack-sum identity', 'P4_budget_identity', 'covered (4 outcomes, symbolic threshold)'),
    ('4', 'inequality <= when some outcome has p_i = 0 < q_i', '-', 'not checked (track substitutes sum q = s3)'),
    ('4a-4d', 'budgets at the four thresholds', 'P4_c_half, P4_c_asymH, P4_c_asymF, P5_two_theta, P5_budget_at_s3p_eq_s3', 'covered'),
    ('4', 'thresholds >= 0 (needed for the <=)', '-', 'not checked'),
    ('5', 'free-party thresholds a(n) >= S/(2T) on H, >= s2/T on S^2', 'P4_auto_thresholds', 'effectively NOT checked: the check is the tautology c + (1-c) = 1'),
    ('4d', 'alpha/beta split', 'P5_alpha_beta_split', 'covered'),
    ('4d', 'kappa inequality', 'P5_kappa_ineq', 'covered'),
    ('4d', 'weighted sum: p_i beta_i = Delta(p_i+q_i)/T and sum p_i kappa_i >= S - Delta(s3-Delta)/T', '-',
     'NOT checked (the track docstring lists "the weighted sum" under P5, but no such check exists)'),
    ('4d', 'Q simplification, Q >= S + Delta', 'P5_Q_simplification, P5_Q_ge_S_plus_Delta', 'covered'),
    ('4a-4d', 'reduction (bathtub) <= (budget integral) -> linear bound on A', 'P6_bound_*', 'partial: P6 solves the already-reduced linear equation; the reduction is by hand'),
    ('5', 'union bound -> T1..T6', 'P6_symH_to_constant1', 'NOT checked: hard-coded ok(..., True); T2..T6 translations absent'),
    ('5', 'implications T5=>T4=>T3, T6=>T2=>T1', 'P5_Q_ge_S_plus_Delta', 'partial'),
    ('6', 'strictness algebra tau >= s3/T > 0 at Delta = 0 (asymmetric rules)', '-', 'NOT checked'),
    ('sharp', 'E resolves D, bad set {0<=n_z<=s3/s1}', 'P7_E_resolves_D, P7_E_good_sets', 'covered (orthonormal-basis property not checked)'),
    ('sharp', "E' resolves D, bad-set measure s3/s", 'P7_Ep_resolves_D, P7_Ep_bad_set', 'covered'),
    ('sharp', "E' band inside [-1,1] for s3/s <= (sqrt5-1)/2", 'P7_Ep_band_inside', 'partial: one point (s3/s = 1/2)'),
    ('region', 'T5 <=> F(Delta,y) > 0 at s1 = 1', '-', 'not checked (F typed directly)'),
    ('region', 'dF/dDelta >= k - 5/8 > 0', 'P9_K1_monotone', 'partial: only the derivative formula'),
    ('region', 'inf s3/s1 = 2/(4k-1); 1/(2k)', 'P9_min_iK1, P9_min_iB', 'covered (P9_min_iB solves a hand-reduced equation)'),
    ('region', 'shape table', 'P9_table', 'covered'),
    ('limits', 'symmetric E/E\' zone bad sets, covering thresholds', '-', 'not symbolic (numerical in track)'),
]
cov = [dict(step=a, item=b, track_check=c, track_status=d) for a, b, c, d in coverage]

res = dict(
    claim_id='K6',
    claim='Every algebraic identity used in the proofs is verified symbolically (33 sympy checks).',
    verdict=dict(refuted=False, overstated=True, confidence='high'),
    labels=dict(independent_symbolic='exact (sympy, independent derivations)',
                numeric_chain='numerical (equal-area grid quadrature, Nelder-Mead adversarial search)',
                setting_check='numerical (float64)'),
    track_rerun=dict(n_checks_passed=n_track, all_ok=all(v.get('ok') for k, v in (rerun or {}).items() if k != 'P9_table'),
                     note='copy of the track script run inside this folder; reproduces 33/33'),
    track_static_audit=dict(hard_coded_true=hard_true,
                            tautological=['P4_auto_thresholds (cH, cF are defined as 1 - S/(2T), 1 - s2/T)'],
                            single_point=['P7_Ep_band_inside'], formula_only=['P9_K1_monotone'],
                            pre_reduced=['P6_bound_* (solve hand-reduced linear equations)', 'P9_min_iB']),
    independent_symbolic=dict(summary=sym['summary'] if sym else None,
                              failures=[c for c in (sym or {}).get('checks', []) if not c['ok']]),
    numeric_chain=[dict(worst_ratio=n['worst_ratio'], bathtub_all_ok=n['bathtub_all_ok'], n_random=n['n_random'],
                        grid=n['grid'], n_adversarial=len(n['adversarial']), elapsed_s=n['elapsed_s']) for n in numer],
    setting_check=setting,
    coverage=cov,
    issues=[
        'Coverage: several algebraic steps used in the proof are not checked by the track script (frame moment identities, '
        'r_i/threshold equivalence, weighted-sum bound in 4d, reduction to each linear bound, translation to T1..T6, '
        'strictness inequalities, monotonicity inequality, general band-inside condition, threshold positivity). '
        'All of them are correct: re-derived here (independent_symbolic.py).',
        'Two of the 33 track checks are vacuous: P6_symH_to_constant1 is ok(..., True, ...); P4_auto_thresholds is a '
        'tautology by construction.',
        'Summary wording: "exact identity sum p_i d_i = s3 - (s1-s2) n_z" holds only if no outcome has p_i = 0 < q_i '
        '(fails e.g. for the computational-basis frame, where the sum is -Delta n_z); in general it is <=, which is what '
        'the proof text uses, so the bounds are unaffected.',
    ],
    files=sorted(os.path.relpath(p, HERE) for p in glob.glob(os.path.join(HERE, '**', '*'), recursive=True) if os.path.isfile(p)),
)
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps(res['verdict']), res['track_rerun'], res['independent_symbolic']['summary'])
for n in res['numeric_chain']:
    print(n)
print(res['setting_check'])
