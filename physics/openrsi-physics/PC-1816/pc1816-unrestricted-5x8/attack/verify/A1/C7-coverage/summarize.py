import json, os, glob
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
S = {}
m = json.load(open(os.path.join(H, 'results', 'search_main.json')))
rows = []
for rec in m['spectra']:
    allr = [d['ratio'] for d in rec['runs']]
    rows.append(dict(s=[round(v, 5) for v in rec['s']], best_ratio_exact16k=rec['best_ratio'],
                     best_ratio_grid400k=rec['best_b_grid400k'] / rec['r_over_s1'], max_run_ratio_8k=max(allr),
                     n_runs=len(allr), n_runs_ge_0999=int(sum(x >= 0.999 for x in allr)), de_ratio=rec['de_ratio'],
                     recovery_random=rec['recovery_rate_random'], recovery_seeded=rec['recovery_rate_seeded']))
S['search_main'] = dict(n_spectra=len(rows), n_distinct=len({tuple(r['s']) for r in rows}),
                        total_runs=sum(r['n_runs'] for r in rows),
                        max_best_ratio=max(r['best_ratio_exact16k'] for r in rows), rows=rows)
for f in sorted(glob.glob(os.path.join(H, 'results', 'search2_*.json'))):
    d = json.load(open(f))
    S[os.path.basename(f)] = [dict(s=[round(v, 5) for v in r['s']], best_ratio=r['best_ratio'], frac_ge_099=r['frac_ge_099'], n=r['n'])
                              for r in d['spectra']]
json.dump(S, open(os.path.join(H, 'results', 'summary.json'), 'w'), indent=1)
print(json.dumps({k: (v if k != 'search_main' else {kk: vv for kk, vv in v.items() if kk != 'rows'}) for k, v in S.items()}, indent=1))
for r in rows: print(r['s'], '%.7f %.7f %.7f' % (r['best_ratio_exact16k'], r['best_ratio_grid400k'], r['max_run_ratio_8k']), r['n_runs'], r['n_runs_ge_0999'])
