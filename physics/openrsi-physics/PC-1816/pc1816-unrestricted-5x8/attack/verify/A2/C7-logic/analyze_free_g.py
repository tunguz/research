import json, collections
d = json.load(open('free_g_results.json'))
full = {k: v for k, v in d.items() if v['deleted_edge'] is None}
sub = {k: v for k, v in d.items() if v['deleted_edge'] is not None}
out = {}
for name, grp in (('full', full), ('subgraphs', sub)):
    c = collections.Counter((int(v['cert_distinct']), int(v['cert_coincident']), v['realized']) for v in grp.values())
    out[name] = {f'cert(d/c)={a}/{b} realized={r}': n for (a, b, r), n in sorted(c.items())}
contra = [k for k, v in d.items() if v['realized'] and v['cert_coincident']]
contra_d = [k for k, v in d.items() if v['realized'] and v['cert_distinct'] and v['min_ray_distance_across_settings'] > 1e-8]
out['contradictions_coincident'] = contra
out['contradictions_distinct_with_distinct_rays'] = contra_d
r10 = [v for v in sub.values() if v['realized'] and v['cert_distinct'] and not v['cert_coincident']]
r00 = [v for v in sub.values() if v['realized'] and not v['cert_distinct']]
out['realized_distinct_only_certified_subgraphs'] = len(r10)
out['  max dmin among them'] = max(v['min_ray_distance_across_settings'] for v in r10) if r10 else None
out['realized_uncertified_subgraphs'] = len(r00)
out['  n with dmin<1e-8'] = sum(v['min_ray_distance_across_settings'] < 1e-8 for v in r00)
out['  max |log g| over realized subgraphs'] = max(v['max_abs_log_g_rel_g1'] for v in sub.values() if v['realized'])
out['  max res2 over realized subgraphs'] = max(v['best_residual2'] for v in sub.values() if v['realized'])
fc = [(v['best_residual2'], v['max_abs_log_g_rel_g1'], v['at_bound'], k) for k, v in full.items() if v['cert_coincident']]
out['certified_coincident_full_cores: n'] = len(fc)
out['  all at |log g| bound'] = all(x[2] for x in fc)
out['  min res2'] = min(fc)
fd = [(v['best_residual2'], v['max_abs_log_g_rel_g1'], v['at_bound'], v['min_ray_distance_across_settings'], k) for k, v in full.items() if not v['cert_coincident']]
out['distinct_only_full_cores'] = sorted(fd)
json.dump(out, open('free_g_summary.json', 'w'), indent=1)
for k, v in out.items():
    print(k, ':', v)
