#!/usr/bin/env python3
import os, json
HERE = os.path.dirname(os.path.abspath(__file__))
def jl(fn):
    p = os.path.join(HERE, fn)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []
todo = json.load(open(os.path.join(HERE, 'todo72.json')))
res = {'verifier': 'N2-independent', 'claim': 'N2',
       'labels': {'all': 'NUMERICAL (floating point; own code: Clarabel with real 4x4 PSD embedding of 2x2 blocks, HiGHS LPs)'}}
# 1. covers at G = I for the 16 W = {I/3} configurations
cI = jl('cover_I3.jsonl')
res['cover_at_I_for_W_I3'] = [{'lib': r['lib'], 'idx': r['idx'], 'T': r['T'], 'converged': r.get('converged'),
                               'own_value': r.get('lp_upper'), 'own_farley_lb': r.get('best_lb'),
                               'track_value': r.get('track_cover_I'), 'lb_gt_T': r.get('lb_gt_T'), 'time_s': r.get('time')} for r in cI]
# 2. W classification
cls = jl('classify72.jsonl')
lm = jl('lmin72.jsonl')
rows = []
for r in cls:
    rows.append({'lib': r['lib'], 'idx': r['idx'], 'track_W': r['track_W'], 'max_lmin': r['max_lmin'],
                 'max_abs_support': r.get('max_support'), 'n_support_dirs': 16})
for r in lm:
    rows.append({'lib': r['lib'], 'idx': r['idx'], 'track_W': r['track_W'], 'max_lmin': r['max_lmin'],
                 'max_abs_support': None, 'n_support_dirs': 0})
def own_class(x):
    if x['max_lmin'] is None:
        return 'empty?'
    if x['max_lmin'] > 1 / 3 - 1e-6:
        if x['max_abs_support'] is None:
            return 'contains_I3'
        return 'I3' if x['max_abs_support'] < 1e-6 else 'larger'
    return 'nonempty-without-I'
for x in rows:
    x['own_class'] = own_class(x)
    x['agrees'] = (x['own_class'] == x['track_W']) or (x['own_class'] == 'contains_I3' and x['track_W'] == 'larger')
res['W_classification'] = rows
res['W_classification_summary'] = {'n_checked': len(rows), 'n_agree': sum(x['agrees'] for x in rows),
                                   'disagree': [x for x in rows if not x['agrees']]}
# 3. robust bounds (own)
res['robust_own'] = jl('robust_own.jsonl')
# 4. adversarial point checks
adv = jl('adv_points_dist.jsonl')
res['adversarial_points'] = [{k: r.get(k) for k in ('lib', 'idx', 'point', 'T', 'converged', 'lp_upper', 'best_lb', 'track_robust', 'below_track_robust', 'le_T', 'time', 'status')} for r in adv]
p = os.path.join(HERE, 'scan_diag.json')
res['diag_config_scan'] = json.load(open(p)) if os.path.exists(p) else None
res['notes'] = [
 'cover_at_I: own column generation at exactly G = I/3 (PointOracle: G + eps I in C(T), eps <= 1e-7); Farley bound with complete DFS pricing; all 16 converged.',
 'W classification: own W model (real 4x4 PSD embedding of the 2x2 blocks, Clarabel); 16 Gell-Mann support values (both signs) for 23 configurations (16 I3, the diagonal one, 6 larger); max lambda_min only for the other 49.',
 'robust_own: own robust Farley bound; outer approximation W_S uses a SUBSET S of the exact word constraints (no numerical cuts); complete DFS over word sets with one joint SDP per generator signature; columns only shape mu.',
 'diag_config_scan: W of e57 [1,4,11,12,16,17] is the segment diag(g,(1-g)/2,(1-g)/2), g in [0.2250,0.24352]; Farley lower bounds at 7 points use the optimistic distance oracle (tol 1e-6), hence are conservative.',
 'adv_points.jsonl (first attempt, eps oracle at numerically computed extreme points) is SUPERSEDED: the eps oracle is fragile at perturbed points (cones with empty interior), e.g. it gave a spurious Farley bound 13.67 at a numerical copy of I/3 where the exact value is 9; the distance oracle reproduces 9.0.',
 'adv_points_dist.jsonl: the extreme-point adversarial pass was stopped early (column generation did not converge within 15 s per point); it is inconclusive and not used.',
]
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
print(json.dumps(res['W_classification_summary'], default=float)[:500])
print('cover_I', [(r['idx'], r['own_value'], r['track_value']) for r in res['cover_at_I_for_W_I3']])
print('robust_own', [(r['lib'], r['idx'], r['robust_lb_all_W'], r['settled']) for r in res['robust_own']])
