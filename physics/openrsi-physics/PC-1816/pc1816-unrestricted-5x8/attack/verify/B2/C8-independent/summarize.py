#!/usr/bin/env python3
"""Collect the C8 re-check results of this folder into c8_verification.json (machine-readable record)."""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11'))


def load(name):
    p = os.path.join(HERE, name)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def main():
    A = load('stageA.jsonl')
    T = load('stageB_trfcores.jsonl')
    L = load('stageB_lmscan.jsonl')
    D = load('stageB_trfdrops.jsonl')
    track = json.load(open(os.path.join(TRACK, 'numeric_control.json')))
    out = {}
    coresA = sorted([r for r in A if r['kind'] == 'core'], key=lambda r: r['core'])
    dropsA = [r for r in A if r['kind'] == 'drop']
    out['lm_S7_64starts'] = {
        'cores_tested': len(coresA), 'cores_realizable': sum(r['realizable'] for r in coresA),
        'least_residual2': min(r['best_residual2'] for r in coresA),
        'argmin_core': min(coresA, key=lambda r: r['best_residual2'])['core'],
        'per_core': {r['core']: r['best_residual2'] for r in coresA}}
    out['trf_S7_24starts'] = {
        'cores_tested': len(T), 'cores_realizable': sum(r['realizable'] for r in T),
        'least_residual2': min(r['best_residual2'] for r in T) if T else None,
        'per_core': {r['core']: r['best_residual2'] for r in sorted(T, key=lambda r: r['core'])}}
    # single-edge deletions
    per = {}
    for r in dropsA:
        per.setdefault(r['core'], [0, 0])
        per[r['core']][0] += 1
        per[r['core']][1] += r['realizable']
    agree = all(per[row['core']][1] == row['drop_one_realizable'] for row in track['rows'])
    unrealA = {(r['core'], r['drop']) for r in dropsA if not r['realizable']}
    realized_trf = [(r['core'], r['drop'], r['best_residual2']) for r in D if r['realizable']]
    out['drops'] = {'total': len(dropsA), 'unrealized_lm_64starts': len(unrealA),
                    'per_core_counts_match_track': agree,
                    'trf_rechecked': len(D), 'trf_realized': realized_trf,
                    'unrealized_after_both_methods': len(unrealA) - len({(c, d) for c, d, _ in realized_trf}),
                    'realized_lm_with_cross_overlap_gt_0.999': sum(1 for r in dropsA if r['realizable']
                                                                    and r['max_cross_overlap'] > 0.999)}
    # conditioning scan
    scan = {}
    for r in L:
        scan.setdefault(r['core'], {})[r['S']] = (r['best_residual2'], r['l_at_bound'], r['g_ratio_log'],
                                                  r['realizable'])
    mono, strict_drop, realizable_any = 0, 0, []
    rows = {}
    for k, d in sorted(scan.items()):
        Ss = sorted(d)
        res = [d[S][0] for S in Ss]
        rows[k] = {str(S): {'res2': d[S][0], 'l_at_bound': d[S][1], 'g_ratio_log': d[S][2]} for S in Ss}
        if all(res[i + 1] <= res[i] * 1.0001 for i in range(len(res) - 1)):
            mono += 1
        if len(res) >= 2 and res[-1] < 1e-2 * res[0]:
            strict_drop += 1
        realizable_any += [(k, S) for S in Ss if d[S][3]]
    out['lm_scan_16starts'] = {'S_values': sorted({r['S'] for r in L}), 'cores': len(scan),
                               'monotone_nonincreasing_in_S': mono,
                               'residual_falls_100x_from_first_to_last_S': strict_drop,
                               'realizable_at_some_S': realizable_any,
                               'l_at_bound_fraction': (float(np.mean([r['l_at_bound'] for r in L])) if L else None),
                               'per_core': rows}
    for name in ('cnf_semantics_check.json', 'compare_archived.json', 'analyze23.json'):
        p = os.path.join(HERE, name)
        if os.path.exists(p):
            out[name[:-5]] = json.load(open(p))
    json.dump(out, open(os.path.join(HERE, 'c8_verification.json'), 'w'), indent=1)
    brief = {k: v for k, v in out.items() if k not in ('cnf_semantics_check', 'compare_archived', 'analyze23')}
    for k in ('lm_S7_64starts', 'trf_S7_24starts', 'lm_scan_16starts'):
        if k in brief:
            brief[k] = {kk: vv for kk, vv in brief[k].items() if kk != 'per_core'}
    print(json.dumps(brief, indent=1))


if __name__ == '__main__':
    main()
