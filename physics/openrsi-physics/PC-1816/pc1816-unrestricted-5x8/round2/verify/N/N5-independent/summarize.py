#!/usr/bin/env python3
"""Collect verifier N5 outputs into results.json."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate/results'


def jl(p):
    p = os.path.join(HERE, p)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


if __name__ == '__main__':
    out = {'verifier': 'N5-independent', 'claim': 'N5', 'label': 'NUMERICAL (independent code: own words/lines/planes, '
           'min-distance cone test, dual cover LP, DFS pricing, own W SOCPs; Clarabel direct; only library ray order imported)'}
    fx = jl('fixed_I_covers.jsonl')
    out['fixed_I_covers'] = [{k: r[k] for k in ('lib', 'idx', 'value', 'complete', 'iters', 'nsolve', 'bad_status', 'time',
                                               'max_feasible_dist', 'min_infeasible_dist')} for r in fx]
    rb = jl('robust_results.jsonl')
    out['robust'] = [{k: r[k] for k in ('lib', 'idx', 'cover_at_I', 'cover_at_I_complete', 'robust_bound_all_W', 'robust_complete',
                                        'n_lazy_cuts', 'n_words_in_Wpp', 'iters', 'bad_solver_status', 'W_supports', 'time')} for r in rb]
    out['robust_sensitivity'] = jl('robust_sensitivity.jsonl')
    out['identity_checks'] = {'e57 [0,10,13,18,21]': 'equals Cabello five bases (axes + Fourier basis and its 3 coordinate sign flips, as in pc1816-variable-state/tools/crosscheck_projective.py)',
                              'real2 [0,22,23,24,25]': 'equals standard basis + 4 sign copies diag(1,+-1,+-1) of the columns of [[1,2,2],[2,1,-2],[2,-2,1]]/3 (followup/README.md)'}
    track = {}
    for f in ('robust_e57_0-10-13-18-21.json', 'robust_real2_0-22-23-24-25.json'):
        t = json.load(open(os.path.join(TR, f)))
        track[f] = {'robust_lb_all_W': t['robust_lb_all_W'], 'cover_seed_point': t['cover_seed_point']}
    out['track_robust_values'] = track
    cc = jl('classify_check.jsonl')
    if cc:
        out['classify_check'] = {
            'n': len(cc), 'n_agree': sum(r['agree'] for r in cc),
            'disagreements': [{k: r.get(k) for k in ('lib', 'idx', 'track_W', 'my_W', 'margin', 'feas_status', 'max_abs_support')}
                              for r in cc if not r['agree']],
            'by_track_class': {c: sum(1 for r in cc if r['track_W'] == c) for c in ('empty', 'I3', 'larger')},
            'max_diff_vs_track_clarabel': max([r['max_diff_vs_track_clarabel'] for r in cc if 'max_diff_vs_track_clarabel' in r], default=None),
            'max_diff_vs_track_scs': max([r['max_diff_vs_track_scs'] for r in cc if 'max_diff_vs_track_scs' in r], default=None),
            'min_margin_empty': min([r['margin'] for r in cc if r['my_W'] == 'empty' and r['margin'] is not None], default=None),
            'max_margin_nonempty': max([r['margin'] for r in cc if r['my_W'] != 'empty' and r['margin'] is not None], default=None),
            'max_abs_support_I3': max([r['max_abs_support'] for r in cc if r['my_W'] == 'I3'], default=None),
            'min_abs_support_larger': min([r['max_abs_support'] for r in cc if r['my_W'] == 'larger'], default=None),
            'unresolved_orbit': [r for r in cc if r['lib'] == 'e57' and r['idx'] == [10, 11, 12, 14, 16, 19]],
        }
    scs = [json.loads(l) for l in open(os.path.join(TR, 'crosscheck_scs.jsonl'))]
    out['track_scs_file_audit'] = {
        'n_records': len(scs), 'n_unique': len({(r['lib'], tuple(r['idx'])) for r in scs}),
        'classes': {c: sum(1 for r in scs if r['clarabel_W'] == c) for c in ('empty', 'I3', 'larger')},
        'all_agree_flags': all(r['agree'] for r in scs),
        'max_diff_vs_clarabel': max(r['max_diff_vs_clarabel'] for r in scs if 'max_diff_vs_clarabel' in r),
        'scs_status_empty': sorted({r.get('scs_status') for r in scs if r['clarabel_W'] == 'empty'}),
        'note': 'SCS agreement criterion in crosscheck_scs.py for non-empty W is max|support| < 1e-3 (I3) vs not; observed I3 max 7.0e-7, larger min 0.021'}
    old = [json.loads(l) for l in open(os.path.join(TR, 'crosscheck_cg_old.jsonl'))]
    out['track_old_cg_file_audit'] = {'records': old, 'note': 'only 2 of the 4 planned cases have records; the log '
                                      'logs/crosscheck_cg_old.log ends with RuntimeError("node limit") from round one max_weight_feasible, '
                                      'so the third case crashed the script and the fourth never ran'}
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1)[:4000])
