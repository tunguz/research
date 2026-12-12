#!/usr/bin/env python3
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
def jl(fn):
    p = os.path.join(HERE, fn)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []
P1 = [json.loads(l) for l in open(SRC + 'lb7_pass1.jsonl')]
P2 = [json.loads(l) for l in open(SRC + 'lb7_pass2.jsonl')]
RC = jl('recheck_pass1.jsonl')
CG = jl('cg_runs.jsonl')
out = {'claim': 'C6 (track E2): early-stopped Farley CG bounds > 6 for 110 of the 112 alive E57 7-orbits never run in round one (min 6.0147); the two all-unimodular orbits defeat CG (1.16 to 3.22) and are settled only by the C1 cliques',
       'label': 'numerical (independent code: exact Z[zeta6] incidence, HiGHS-LP cutting-plane cone oracle, closed-set B&B pricing)'}
lbs = sorted(r['lb'] for r in P1)
out['archive_consistency'] = {'pass1_records': len(P1), 'pass1_above_6': sum(1 for x in lbs if x > 6 + 1e-6),
                              'pass1_min_above_6': min(x for x in lbs if x > 6), 'pass1_unresolved': [[r['idx'], r['lb']] for r in P1 if r['lb'] <= 6],
                              'pass2': [[r['idx'], r['lb']] for r in P2]}
if RC:
    disc = [r for r in RC if abs(r['U_mine'] - r['claimed_U_up']) > 1e-7 or r['n_viol'] or not r['U_mine_exact']
            or r['dropped_unexcludable'] or r['neg_mu'] or abs(r['stored_sum_mu'] - r['claimed_sum_mu']) > 1e-9]
    out['stored_dual_recheck'] = {
        'records_checked': len(RC), 'all_U_match_within_1e-7': not disc, 'discrepancies': [[r['idx'], r['claimed_U_up'], r['U_mine']] for r in disc],
        'records_with_lb_mine_gt_6': sum(1 for r in RC if r['lb_mine'] > 6 + 1e-6), 'min_lb_mine': min(r['lb_mine'] for r in RC),
        'argmin': min(RC, key=lambda r: r['lb_mine'])['idx'],
        'max_abs_U_diff': max(abs(r['U_mine'] - r['claimed_U_up']) for r in RC),
        'oracle_ambiguous_declared_feasible_total': sum(r['oracle']['cut_cap'] for r in RC),
        'oracle_odd_status_total': sum(r['oracle']['odd'] for r in RC),
        'oracle_calls_total': sum(r['oracle']['calls'] for r in RC),
        'nodes_total': sum(r['nodes'] for r in RC), 'time_total_s': sum(r['time'] for r in RC)}
if CG:
    out['independent_cg'] = [{'idx': r['idx'], 'seed': r['seed'], 'lb': r['lb'], 'verdict': r['verdict'], 'tries': r['tries'],
                              'archived_pass1_lb': next((p['lb'] for p in P1 if p['idx'] == r['idx']), None),
                              'time_s': r['time'], 'oracle': r['oracle']} for r in CG]
for fn in ('clique_check_hard.json', 'unimodular_check.json', 'hard_dual_check.json'):
    p = os.path.join(HERE, fn)
    if os.path.exists(p):
        out[fn.replace('.json', '')] = json.load(open(p))
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps(out, indent=1)[:6000])
CGL = jl('cg_hard_long.jsonl')
if CGL:
    out['independent_cg_hard_long'] = [{'idx': r['idx'], 'seed': r['seed'], 'lb': r['lb'], 'verdict': r['verdict'], 'tries': r['tries'], 'time_s': r['time']} for r in CGL]
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
# hard-orbit CG logs (runs separated where 'it' restarts at 0)
hl = {}
for name in ('10-11-12-13-14-16-19', '10-11-13-14-16-18-19'):
    p = os.path.join(HERE, 'logs', 'cg_%s.log' % name)
    if not os.path.exists(p):
        continue
    runs = []
    for l in open(p):
        d = json.loads(l)
        if d['it'] == 0:
            runs.append([])
        runs[-1].append(d)
    hl[name] = [{'iters': len(r), 'usize': r[-1]['U'], 'best_farley_lb': max(x['lb'] for x in r), 'last_restricted_lp': r[-1]['lp'],
                 'iters_with_exact_pricing': sum(1 for x in r if x['exact']), 'wall_s': r[-1]['t']} for r in runs]
out['hard_orbit_cg_logs'] = hl
out['notes'] = ['cg seed 777 runs: 10 lowest-bound orbits + the 2 hard orbits, 150 s each, word samples 300/700/all, node cap 20000 per pricing',
                'second hard-orbit run (seed 991, orbit 10-11-12-13-14-16-19) was stopped by me after ~7 min (pricing capped at every late iteration, restricted LP ~11.34 on 300 words); its orphaned pool worker was killed ~30 s later, so for ~30 s three of my processes ran (cap 2)',
                'cg retry (seed 4242, 330 s) for orbit 1-4-8-10-12-14-15, the one low orbit my seed-777 run left unresolved at 3.5']
CR = jl('cg_retry.jsonl')
if CR:
    out['independent_cg_retry'] = [{'idx': r['idx'], 'seed': r['seed'], 'lb': r['lb'], 'verdict': r['verdict'], 'tries': r['tries'], 'time_s': r['time']} for r in CR]
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
for fn in ('margin_check.json', 'margin_fix.json'):
    p = os.path.join(HERE, fn)
    if os.path.exists(p):
        out[fn.replace('.json', '')] = json.load(open(p))
out['verdict'] = {
    'refuted': False, 'overstated': True,
    'first_sentence': 'reproduced: 112 records, 110 bounds > 6, min 6.014706 at (1,4,7,10,11,13,15); all 110 stored dual certificates re-priced with independent code give the identical U (max |diff| 4.4e-16); independent CG (own seeds/columns/pricing) exceeds 6 on all 10 lowest-bound orbits',
    'second_sentence': 'archived numbers (1.155/1.467 pass1, 3.130/3.224 pass2) reproduced as outputs, but they are artifacts of node-capped pricing: re-pricing the stored pass-2 duals gives U = 6 (orbit 10-11-13-14-16-18-19, Farley 12.0) and U = 9.5 (orbit 10-11-12-13-14-16-19, Farley 11.37; pairwise-clique bound U <= 13 gives >= 8.31 even counting near-feasible pairs as compatible). So CG duals do certify > 6 for these two orbits too; they do not defeat CG, only the capped pricing.',
    'label': 'numerical'}
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
