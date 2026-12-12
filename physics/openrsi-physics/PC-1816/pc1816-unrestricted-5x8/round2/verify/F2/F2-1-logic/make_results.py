#!/usr/bin/env python3
"""Collect the auditor's checks for claim F2-1 into results.json."""
import json
import os

D = os.path.dirname(os.path.abspath(__file__))


def jload_log(name):
    p = os.path.join(D, name)
    if not os.path.exists(p):
        return None
    s = open(p).read()
    if '{' not in s:
        return {'raw': s.strip()[:2000]}
    try:
        d, _ = json.JSONDecoder().raw_decode(s[s.index('{'):])
        return d
    except Exception:
        return {'raw': s.strip()[:2000]}


def lines_json(name):
    p = os.path.join(D, name)
    out = []
    if not os.path.exists(p):
        return out
    for ln in open(p):
        ln = ln.strip()
        if ln.startswith('{'):
            try:
                out.append(json.loads(ln))
            except Exception:
                out.append({'raw': ln})
        elif ln.startswith('=='):
            out.append({'label': ln})
    return out


res = {
    'claim_id': 'F2-1',
    'claim': ('Seven Alice bases {standard} u {diag(1,1,zeta^b)F, b=0..5}: any state with a pure component whose '
              'Alice marginal satisfies ||3 rho_A - I||_F <= 1/5 admits no perfect game with <= 6 Bob settings '
              '(arbitrary finite Bob POVMs).'),
    'track_checker_main_run': jload_log('run_verify_bp_main.log'),
    'track_checker_controls': lines_json('run_verify_bp_controls.log')[:2] + lines_json('run_verify_bp_controls2.log'),
    'track_checker_other_certs': lines_json('run_other_certs.log'),
    'independent_exact_verifier': jload_log('indep_verify_r020.log'),
    'ilp_cap_crosscheck': jload_log('ilp_cap_r020.log'),
    'consistency_at_I3': json.load(open(os.path.join(D, 'consistency_I.json'))) if os.path.exists(
        os.path.join(D, 'consistency_I.json')) else None,
    'margin_and_cut_traces': open(os.path.join(D, 'margin_and_cut_traces.log')).read().strip().splitlines()
    if os.path.exists(os.path.join(D, 'margin_and_cut_traces.log')) else None,
}
if res['consistency_at_I3']:
    c = res['consistency_at_I3']
    res['consistency_at_I3'] = {k: c[k] for k in ('n_cols', 'max_weighted_weight', 'n_separated_cols',
                                                  'weights_of_size_1080_or_722', 'sdp_max_residual')}
    res['consistency_at_I3']['n_sdp_checks'] = len(c['sdp_checks'])
json.dump(res, open(os.path.join(D, 'results.json'), 'w'), indent=1)
print(json.dumps(res, indent=1)[:3000])
