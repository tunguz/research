import json, glob
out = {'fractional_povm_cover_G_eq_I': [], 'conservative_projective_lp': [], 'conservative_seeded_cg': [], 'exact': []}
for f in sorted(glob.glob('res_*.json')) + ['r2_0-2-8-11-18-20_scs.json']:
    d = json.load(open(f))
    out['fractional_povm_cover_G_eq_I'].append({k: d[k] for k in ('lib', 'idx', 'solver', 'value', 'best_lb', 'status', 'socp_calls',
                                                                 'min_dist_infeasible', 'max_dist_feasible')} | {'file': f})
for f in ['conservative_lp_real2.jsonl', 'conservative_lp_e57.jsonl']:
    for l in open(f):
        out['conservative_projective_lp'].append(json.loads(l))
for f in sorted(glob.glob('seeded_real2_*.json')):
    d = json.load(open(f))
    out['conservative_seeded_cg'].append({'lib': d['lib'], 'idx': d['idx'], 'status': d['status'], 'best_farley': d['best_farley'],
                                          'restricted_lp_final': d['hist'][-1][1], 'iters': len(d['hist'])})
d = json.load(open('exact_real2_0-2-8-11-18-20.json'))
out['exact'].append({k: d[k] for k in ('lib', 'idx', 'upper_bound_exact', 'lower_bound', 'lower_bound_exact', 'W_exact_max_mu_over_excludable', 'stats')})
json.dump(out, open('C8_results.json', 'w'), indent=1)
for k, v in out.items():
    print(k)
    for r in v:
        print('  ', r)
