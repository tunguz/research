#!/usr/bin/env python3
"""Assemble results.json for the F2-5 stress verification."""
import json
import os
import glob

HERE = os.path.dirname(os.path.abspath(__file__))


def lastjson(path):
    out = None
    if not os.path.exists(path):
        return None
    for line in open(path):
        line = line.strip()
        if line.startswith('{'):
            try:
                out = json.loads(line)
            except Exception:
                pass
    return out


def alljson(path):
    out = []
    if not os.path.exists(path):
        return out
    for line in open(path):
        line = line.strip()
        if line.startswith('{'):
            try:
                out.append(json.loads(line))
            except Exception:
                pass
    return out


res = {'claim': 'F2-5', 'lens': 'stress', 'label': 'numerical (floating-point SOCP oracles, HiGHS LP)'}
res['reproduction_with_track_code_copy'] = {
    'chk008': lastjson(os.path.join(HERE, 'repro', 'logs', 'region_chk008.log')),
    'price_mu_r021': lastjson(os.path.join(HERE, 'repro', 'logs', 'price_mu_r021.out')),
    'whole_multi_rerun_iterations': alljson(os.path.join(HERE, 'repro', 'logs', 'piece_whole_multi.log')),
}
res['independent_pricing_of_stored_duals'] = {}
for f in sorted(glob.glob(os.path.join(HERE, 'results', 'check_*.json'))):
    d = json.load(open(f))
    res['independent_pricing_of_stored_duals'][d['tag']] = {k: d.get(k) for k in (
        'mu_file', 'radius', 'cuts', 'mu_sum', 'support', 'max_weight', 'claimed_U', 'farley_bound', 'argmax_words',
        'nodes', 'oracle_calls', 'solver_failures', 'argmax_witness', 'near_threshold_count_1e-4',
        'near_threshold_count_1e-6', 'time')}
for name in ('pairs', 'controls'):
    p = os.path.join(HERE, 'results', '%s.json' % name)
    if os.path.exists(p):
        res[name] = json.load(open(p))
for name in ('control_cabello', 'near_bcs02', 'near_ball008', 'heavy_infeasible_whole', 'heavy_infeasible_all'):
    p = os.path.join(HERE, 'results', '%s.json' % name)
    if os.path.exists(p):
        res[name] = json.load(open(p))
res['notes'] = [
    'ball010_region: the dual stored in fourier/uniform/data/region_ball0.1.json is the FINAL iterate (iteration 52, Farley 4.9; '
    'the file has no best_cap key, i.e. it was written by an older cg.py that returned the last dual), not the iteration-11 dual '
    'behind the logged 6.36. 6.36 is therefore log-only; it is implied by the stored and independently re-priced piece_ball010 dual (6.611 at r = 0.1).',
    'mu200: the weights priced at r = 0.21 are the r = 0.2 dual floored to multiples of 1/200 (sum 6.89): cap 1.06 at r = 0.2 (bound 6.5), '
    'cap 1.18 at r = 0.21 (5.839). The unfloored r = 0.2 dual (sum 7) gives cap 1.18 at r = 0.21, i.e. 5.932.',
    'whole_multi: the track saved no dual for the 5.31 Farley bound; the run was re-executed here with a copy of the track code '
    '(init fixed_I + fixed_D04 + fixed_Q3 = 4908 columns, 552 exact cuts, multi 30); iterations 0-3 reproduce the original log exactly '
    'and the captured iteration-3 dual (results/ckpt_whole_multi_iter3.json) was re-priced with the independent oracle: cap 1.3184668, bound 5.3092.',
    'CPU note: between about 10:17 and 10:25 the independent checks used Clarabel default direct_solve_method=auto, which picked a '
    'multithreaded backend for some solves (check bcs02 averaged about 1.7 cores; check mu200_r020 used about 9 cores for about 11 s '
    'before it was killed and re-run). Fixed by direct_solve_method=qdldl, max_threads=1; results are unaffected.',
]
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print('written', os.path.join(HERE, 'results.json'))
