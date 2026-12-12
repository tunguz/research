#!/usr/bin/env python3
"""Collect the N2 stress-verification outputs into results.json."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def jl(p):
    p = os.path.join(HERE, p)
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.exists(p) else []


def main():
    out = {'claim': 'N2', 'lens': 'stress (adversarial)', 'labels': 'all checks NUMERICAL (Clarabel SOCP, HiGHS LP, CVXPY); no exact certificates produced here'}
    out['positive_controls_and_unresolved'] = json.load(open(os.path.join(HERE, 'controls_unres.json')))
    I3 = jl('I3_generous.jsonl')
    out['generous_cone_vs_trackN_sanity'] = I3[0] if I3 else None
    out['I3_generous_reruns_at_I'] = [{k: r[k] for k in ('lib', 'idx', 'T', 'generous_best_lb', 'complete', 'lp', 'n_borderline_accepted')}
                                      for r in I3[1:]]
    out['robust_subset_generous_e57_1-4-11-12-16-17'] = json.load(open(os.path.join(HERE, 'robsub_generous.json')))['robust_generous'] \
        if os.path.exists(os.path.join(HERE, 'robsub_generous.json')) else None
    out['single_round_robust_generous'] = jl('single_generous.jsonl')
    rep = {}
    for fn in sorted(glob.glob(os.path.join(HERE, 'reprice_*.json'))):
        d = json.load(open(fn))
        rep[os.path.basename(fn)] = d
    out['robust_cg_reproduced_and_generously_repriced'] = rep
    dumps = {}
    for fn in sorted(glob.glob(os.path.join(HERE, 'dump_*.jsonl'))):
        recs = [json.loads(l) for l in open(fn)]
        fin = [r for r in recs if 'final_best_lb' in r]
        dumps[os.path.basename(fn)] = {'rounds': len([r for r in recs if 'lp' in r]),
                                       'final_best_lb': fin[0]['final_best_lb'] if fin else None,
                                       'time': fin[0]['time'] if fin else None}
    out['robust_cg_reproductions'] = dumps
    sc = jl('support_check.jsonl')
    out['support_function_independent_check'] = [{'lib': r['lib'], 'idx': r['idx'], 'W_class': r['W_class'],
                                                  'max_abs_diff_vs_trackN': r['max_abs_diff'],
                                                  'max_mine_minus_trackN': r['max_mine_minus_theirs'],
                                                  'box_padding_used_by_trackN': 1e-7} for r in sc]
    wit = {}
    for fn in sorted(glob.glob(os.path.join(HERE, 'witness_*.json'))):
        wit[os.path.basename(fn)] = json.load(open(fn))
    out['witness_point_attack_(stopped_early,_uninformative_point_CG)'] = wit
    if os.path.exists(os.path.join(HERE, 'fourier7_sym.json')):
        out['positive_control_fourier7_symmetrised_ipm'] = json.load(open(os.path.join(HERE, 'fourier7_sym.json')))
    out['verdict'] = {'refuted': False, 'overstated': False,
                      'summary': ('All checked parts reproduce and survive a generous (distance <= 1e-6) cone test: 16/16 W={I/3} covers at I, '
                                  '10 robust_cg runs reproduced (9 to the last digit, 1 (u12 [0,1,19,25,47,53]) with a stronger bound 9.0 under the current code, all generous-repriced identically), '
                                  '5 single-round robust bounds, the e57 [1,4,11,12,16,17] subset bound 8.0, box supports for 6 configurations, '
                                  'validity of 294 linear cuts.  All numerical.'),
                      'not_checked': 'about 40 of the 56 robust bounds individually (all >= 7.2, most >= 7.5); exactness of W = {I/3}'}
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('written', len(json.dumps(out)))


if __name__ == '__main__':
    main()
