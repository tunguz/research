#!/usr/bin/env python3
"""Aggregate the verifier N6-logic checks into results.json."""
import glob
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))


def rd(fn):
    p = os.path.join(HERE, fn)
    return open(p).read() if os.path.exists(p) else None


def jl(fn):
    p = os.path.join(HERE, fn)
    return [json.loads(l) for l in open(p) if l.strip().startswith('{')] if os.path.exists(p) else []


out = {'claim': 'N6', 'verifier': 'N6-logic'}
out['exact_track_verifier_rerun'] = {'log': 'rerun_verify_wempty_e57_seven.log', 'text': rd('rerun_verify_wempty_e57_seven.log'),
                                     'label': 'exact'}
t = rd('indep_exact_check_all.log') or ''
m = re.findall(r'^\{.*\}$', t, re.M)
out['exact_independent_checker'] = {'script': 'indep_exact_check.py', 'result': json.loads(m[-1]) if m else None,
                                    'label': 'exact'}
if os.path.exists(os.path.join(HERE, 'mutation_test.json')):
    out['mutation_test'] = json.load(open(os.path.join(HERE, 'mutation_test.json')))
if os.path.exists(os.path.join(HERE, 'orbit_count.json')):
    out['orbit_count'] = json.load(open(os.path.join(HERE, 'orbit_count.json')))
rob = {}
for fn in sorted(glob.glob(os.path.join(HERE, 'robust_U_*.json'))):
    d = json.load(open(fn))
    rob['-'.join(map(str, d['idx']))] = {'replayed_best_lb': d['replay']['best_lb'],
                                         'clarabel_status_counts': d['replay']['clarabel_status_counts_fastcone'],
                                         'U_replay': d['replay']['U_at_best'],
                                         'U_conservative': d['conservative']['U_conservative'],
                                         'conservative_tol': d['conservative']['tol_dist'],
                                         'conservative_exact': d['conservative']['exact'],
                                         'farley_lb_conservative': d['conservative']['farley_lb_conservative']}
out['farley_replays_small_orbits'] = {'label': 'numerical', 'by_orbit': rob}
if os.path.exists(os.path.join(HERE, 'check_final_mu_10-11-13-14-16-18-19.json')):
    out['check_37p2_final_duals'] = json.load(open(os.path.join(HERE, 'check_final_mu_10-11-13-14-16-18-19.json')))
p = os.path.join(HERE, 'rerun_symcg_I_10-11-12-13-14-16-19.json')
if os.path.exists(p):
    d = json.load(open(p))
    out['rerun_symcg_29p8'] = {k: v for k, v in d.items() if k not in ('hist', 'final_mu', 'final_columns_hex', 'words')}
    out['rerun_symcg_29p8']['hist_tail'] = d['hist'][-4:]
p = os.path.join(HERE, 'recheck_U_29p8.json')
if os.path.exists(p):
    out['recheck_U_29p8_conservative'] = json.load(open(p))
p = os.path.join(HERE, 'rerun_29p8_master_check.json')
if os.path.exists(p):
    out['rerun_29p8_master_check'] = json.load(open(p))
out['subset_consistency'] = jl('subset_consistency.jsonl')
out['verdict'] = {
    'refuted': False, 'overstated': False,
    'exact_part': '470/470 W-emptiness certificates verified exactly by the track verifier (rerun) and by an independent exact checker tied to the classification ray library; mutation test non-vacuous; the 644 job orbits are a complete irredundant orbit list (Burnside, 432-element group).',
    'numerical_part': 'W = {I/3} for the 10 orbits supported by a per-word point test (I/3 in W, 0/32 perturbed points in W at eps 1e-3 and 1e-5). All 8 small Farley bounds reproduced to all digits; U re-derived with a conservative distance oracle (identical). 37.2 confirmed from stored final duals (conservative U = 1.000000005; all master columns cone-feasible). The 29.8 orbit reran to convergence: fractional cover at I = 39.0 (conservative U = 1.0; all 1257 master columns cone-feasible), so 29.8 is a valid but weaker lower bound.',
    'notes': ['10/133/31 split of non-empty W is numerical (support threshold 1e-6); two of the 133 have max support only 3.4e-5 and 3.8e-5', 'FastCone treats InsufficientProgress as infeasible (<=13 occurrences per replay); conservative re-pricing shows no effect on any reported bound']}
for fn in sorted(glob.glob(os.path.join(HERE, 'w_point_test_eps*.json'))):
    out[os.path.basename(fn)[:-5]] = json.load(open(fn))
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print('wrote results.json with keys', list(out))
