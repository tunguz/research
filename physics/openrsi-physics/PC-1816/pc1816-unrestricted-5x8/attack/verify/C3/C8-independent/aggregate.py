import json, glob, os
out = {'description': 'Independent re-check of claim C8 (track C3). Own code: c8lib.py (dual separation SOCP via Clarabel direct API, '
       'infeasibility only with verified separators), run_c8.py (LCM closed-set enumeration of all excludable subsets of a word subset + HiGHS LP), '
       'cg_full.py (column generation over all words with exact branch-and-bound pricing on the closed-set lattice; Farley bounds). '
       'All results numerical (floating point); every "not excludable" decision is backed by a separator verified with margin 1e-7.',
       'subset_runs': {}, 'full_cg': {}, 'checks': {}}
for f in sorted(glob.glob('out/*_40.json')) + sorted(glob.glob('out/*_80.json')):
    r = json.load(open(f))
    out['subset_runs'][os.path.basename(f)] = {'name': r['name'], 'unexcludable_at_I': r.get('unexcludable_at_I'),
        'W_G_lambda_min': r.get('W_G_lambda_min'), 'unexcludable_at_W': r.get('unexcludable_at_W'),
        'subsets': [{k: s[k] for k in ('seed', 'size', 'lp', 'complete', 'maximal_sets', 'max_set_size', 'time', 'stats_delta')} for s in r['subsets']]}
for f in sorted(glob.glob('out/cg_*_full.json')):
    r = json.load(open(f))
    out['full_cg'][r['name'] + ' @ ' + r['state']] = {k: r.get(k) for k in ('n_words', 'complete', 'fractional_cover', 'best_lb', 'lp_restricted',
                                                                           'int_upper_from_cols', 'int_sizes', 'ncols', 'seed_columns', 'stats')}
for f in ['out/gauss13_18_I_margin.json', 'out/primal_check_SCS.json']:
    if os.path.exists(f):
        out['checks'][os.path.basename(f)] = json.load(open(f))
json.dump(out, open('results_C8.json', 'w'), indent=1)
for k, v in out['full_cg'].items():
    print(k, v['complete'], v['fractional_cover'], v['best_lb'], v['int_upper_from_cols'])
