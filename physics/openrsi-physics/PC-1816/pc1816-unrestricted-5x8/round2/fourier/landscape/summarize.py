#!/usr/bin/env python3
"""Collect track F1 results into results.json and landscape.json."""
import json, glob, os
import numpy as np

def jl(fn):
    return [json.loads(l) for l in open(fn)] if os.path.exists(fn) else []

out = {'track': 'F1 (seven-basis Fourier configuration: W landscape and 7x6 construction)',
       'configuration': "mubF6_s6:000|001|002|003|004|005 = standard basis + diag(1,1,zeta^b) F, b=0..5 (21 rays, 7 bases, 2187 words)",
       'generators': '90 special lines (21 Alice-ray lines, 54 cross lines with 2 incidences, 12 incidence-4 lines, 3 trine lines with 7 incidences) + 21 planes',
       'symmetry_group': {'order': 72, 'description': 'swap(e1,e2)^s * diag(1, omega^j, zeta^b) (j in Z3, b in Z6), with or without complex conjugation; '
                          'fixed set of the whole group within trace-one Hermitian matrices = diag(g,g,1-2g)'}}
# W map
wm = jl('w_map.jsonl')
wf = json.load(open('w_faces.json')) if os.path.exists('w_faces.json') else {}
ev = np.array([r['eig'] for r in wm]) if wm else None
out['W_map'] = {'directions': len(wm), 'all_maximisers_verified_in_W': all(r['verified'] for r in wm),
                'relaxation_words_W_A': 108, 'distinct_maximisers_up_to_symmetry': 58,
                'eig_min_sampled': float(ev[:, 0].min()) if wm else None, 'eig_max_sampled': float(ev[:, 2].max()) if wm else None,
                'max_dist_from_I3_sampled': max(r['dist_I3'] for r in wm) if wm else None,
                'G33_range': [wf.get('min_G33', {}).get('value'), wf.get('max_G33', {}).get('value')],
                'face_G33_min_extent': max((f['dist_I3'] or 0) for f in wf.get('face_min_G33', [])) if wf else None,
                'special_boundary_points': wf.get('special_points'),
                'state_conditions_m13': 'sampled eigenvalues in [0.2209, 0.4016] give s1/s3 <= 1.35: s1 < s2+s3 and s1 <= 26 s3 hold at every sampled point (numerical)'}
# landscape
pts = {p['label']: p for p in json.load(open('pts_landscape2.json'))}
cl = json.load(open('point_clique.json')) if os.path.exists('point_clique.json') else {}
if os.path.exists('point_clique_b.json'):
    cl.update(json.load(open('point_clique_b.json')))
land = {}
for fn in sorted(glob.glob('cg_*.jsonl')):
    for r in jl(fn):
        lab = r['label']
        if 'lp_final' not in r:
            continue
        prev = land.get(lab)
        if prev and prev.get('complete') and not r.get('complete'):
            continue
        land[lab] = {'label': lab, 'kind': pts.get(lab, {}).get('kind', 'test point'), 'eig': [round(x, 5) for x in r['eig']], 'stab': r['stab'],
                     'fractional_upper_restricted_LP': round(r['lp_final'], 4), 'complete': r['complete'],
                     'fractional_lower_farley': round(r['best_lb'], 4), 'integer_upper': r.get('int_upper'),
                     'int_sizes_top': (r.get('int_sizes') or [])[:10], 'cg_time_s': r.get('time'), 'source': fn}
for lab, c in cl.items():
    if lab in land:
        land[lab]['integer_lower_pairwise_clique'] = c['lower_bound']
        land[lab]['clique_search_complete'] = c['clique_search_complete']
out['landscape'] = sorted(land.values(), key=lambda r: r['fractional_upper_restricted_LP'])
json.dump(out['landscape'], open('landscape.json', 'w'), indent=1)
# uniform bound
ub = {}
for fn in ['gf_bb3_run1_nonconservative.json', 'gf_bb5_status.json', 'gf_bb5_dist.json', 'gf_bb5_status.verify.json', 'gf_bb5_dist.verify.json', 'gf_bb5_tau1.json', 'gf_bb5_tau1.verify.json']:
    if os.path.exists(fn):
        d = json.load(open(fn))
        d.pop('leaves_over_tau', None)
        ub[fn] = d
out['uniform_bound'] = {'weights': {'orbit (e1;0,0,0,0,1,1) [72 words]': '31/696 each', 'orbit (e1;0,0,0,1,1,1) [36]': '31/522 each',
                                    'orbit (e1;0,0,0,1,1,2) [72]': '1/72 each', 'orbit (e1;0,0,1,0,1,1) [36]': '19/1044 each', 'total': 7},
                        'statement': 'no closed word set whose eligible cone meets W_A (contains W) has weight >= 7/6 '
                                     '=> every Bob setting at every state excludes weight < 7/6 => at least 7 Bob settings at every state',
                        'runs': ub}
out['uniform_bound']['strongest'] = ('tau = 1.0001 run complete (conservative statuses) and verified by exact integer replay with threshold 2089/2088: '
    'every closed word set whose eligible cone meets W_A has weight <= 1 (attained by the 7 sets of the I/3 cover); hence at every state the all-POVM '
    'fractional cover is >= 7 and at least 7 Bob settings are needed; even with a separate marginal per Bob setting the fractional cover is 7.')
out['uniform_bound']['fixed_G_crosscheck'] = jl('gf_fixed.jsonl')
out['pool_check'] = json.load(open('cegar_pool300.json')) if os.path.exists('cegar_pool300.json') else None
out['big_closed_sets'] = {'closed_set_orbits_size_ge_600': 6533, 'meeting_W': 27,
                          'all_meeting_sets_feasible_at_I3': True,
                          'generator_types_used': 'Alice-ray lines e1/e2/e3, trine lines (1,-omega^k,0), incidence-4 lines in span(e1,e3)/span(e2,e3); no planes, no cross lines'}
out['least_integer_cover_found'] = {'value': 7, 'where': 'G = I/3 only (1080-word trine+e3 POVM + six 722-word bases)', 'elsewhere': 'every other tested point: integer upper bounds 19-85, pairwise-incompatibility lower bounds 10-56 (d334: complete fractional 40)'}
out['min_fractional_cover_found'] = {'value': 7.0, 'where': 'I/3 (complete column generation); uniform lower bound 6.9993 on all of W from the tau=1.0001 run'}
out['open_issues'] = [
 'Uniform bound is numerical: 2467 (tau=1.0001) / 1275 (tau=7/6) generator sets were declared to miss W_A by Clarabel (PrimalInfeasible); exact certificates (Hermitian separators H in cone(E)* with -H - delta I in sum_w K(w)*) not produced (871 maximal sets, 854 orbits for tau=7/6).',
 'CG at points other than I/3 and diag(.3,.3,.4) not converged (3-minute cap, node budget 1500): values are restricted-LP upper bounds; per-point lower bounds come from pairwise-incompatible word cliques (candidates = top-320 dual-support words, 120 s clique search).',
 'closed-set BFS at threshold 300 stopped (memory); threshold 600 complete; five closed sets (700, 670, 635, 624, 610 words) returned InsufficientProgress in the W_A test (irrelevant to the bound).',
 'MILP pricing and Benders variants stopped as too slow; full W-compatibility graph run (w_pairs.py) died without output and was replaced by wq_pairs.py on the weight support.',
 'State conditions checked only at sampled points (eigenvalues 0.2209-0.4016).']
json.dump(out, open('results.json', 'w'), indent=1)
print(json.dumps({k: (v if k not in ('landscape',) else len(v)) for k, v in out.items()}, indent=1)[:3000])
