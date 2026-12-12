#!/usr/bin/env python3
"""Collect the C7 stress-test results into results/C7_verify_summary.json."""
import glob, json, os
HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, 'results')

def load_jsonl(p):
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []

def main():
    st = json.load(open(os.path.join(R, 'static_check.json')))
    st.pop('unevaluated_reps', None)
    rr = []
    for f in sorted(glob.glob(os.path.join(R, 'robust_recheck_*.jsonl'))):
        for r in load_jsonl(f):
            rr.append({'batch': os.path.basename(f), 'idx': r['idx'], 'stored_lb': r['stored_lb'], 'replay_lb': r['replay_lb'],
                       'reproduced': r['reproduced'], 'replay_tries': r.get('replay_tries'), 'sum_mu': r.get('sum_mu'),
                       'W_track': r.get('W_track'), 'W_robust': r.get('W_robust'), 'robust_complete': r.get('W_robust_complete'),
                       'robust_lb': r.get('robust_lb'), 'robust_stats': r.get('robust_stats'),
                       'worst_certificate_trace': r.get('worst_certificate_trace')})
    uniq = {tuple(x['idx']): x for x in rr}
    out = {
        'static': st,
        'generator_check': json.load(open(os.path.join(R, 'generator_check.json'))),
        'separation_all': json.load(open(os.path.join(R, 'separation_all.json'))),
        'monotone_check': {k: v for k, v in json.load(open(os.path.join(R, 'monotone_check.json'))).items() if k != 'rows_with_ub'},
        'monotone_frac_check': {k: v for k, v in json.load(open(os.path.join(R, 'monotone_frac_check.json')))['summary'].items() if k != 'tightest'},
        'positive_control': json.load(open(os.path.join(R, 'positive_control.json'))),
        'check_11': json.load(open(os.path.join(R, 'check_11.json'))),
        'robust_rechecks': rr,
        'robust_summary': {
            'records_rechecked': len(uniq),
            'reproduced_exactly': sum(1 for x in uniq.values() if x['reproduced']),
            'not_reproduced': [x['idx'] for x in uniq.values() if not x['reproduced']],
            'min_robust_lb': min(x['robust_lb'] for x in uniq.values() if x['robust_lb'] is not None),
            'all_robust_lb_gt_6': all(x['robust_lb'] is not None and x['robust_lb'] > 6 + 1e-6 for x in uniq.values()),
            'all_W_robust_equal_W_track': all(abs(x['W_robust'] - x['W_track']) < 1e-9 for x in uniq.values()),
            'uncertified_prunings_total': sum((x['robust_stats'] or {}).get('uncertified_treated_feasible', 0) for x in uniq.values()),
            'certified_prunings_total': sum((x['robust_stats'] or {}).get('certified_infeasible', 0) for x in uniq.values()),
            'worst_certificate_trace': max(x['worst_certificate_trace'] for x in uniq.values()),
        },
        'probe_unevaluated (outside the claim)': load_jsonl(os.path.join(R, 'probe_unevaluated.jsonl')),
    }
    json.dump(out, open(os.path.join(R, 'C7_verify_summary.json'), 'w'), indent=1)
    print(json.dumps(out['robust_summary'], indent=1))
    print('probe:', [(p['idx'], round(p['lb'], 4)) for p in out['probe_unevaluated (outside the claim)']])

if __name__ == '__main__':
    main()
