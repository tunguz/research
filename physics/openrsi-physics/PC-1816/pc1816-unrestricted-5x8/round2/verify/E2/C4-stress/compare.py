#!/usr/bin/env python3
"""Compare (a) the re-run of E2's wset7.py (w_check.jsonl), (b) the
relaxation-free full-word SDP (full_all.jsonl) and (c) the witness checks
(witness_check.jsonl) with E2's stored results/wset7.jsonl.  Writes compare.json."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/'
R = json.load(open(E2 + 'results.json'))
orig = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(E2 + 'results/wset7.jsonl')}
lab = {}
for i in R['W_larger_than_I3']: lab[tuple(i)] = 'larger'
for i in R['W_equal_I3']: lab[tuple(i)] = 'I3'
for x in R['W_ambiguous_1e-5']: lab[tuple(x[0])] = 'ambiguous'


def load(fn):
    p = os.path.join(HERE, fn)
    return {tuple(json.loads(l)['idx']): json.loads(l) for l in open(p)} if os.path.exists(p) else {}


out = {}
rep = load('w_check.jsonl')
if rep:
    flag_mis = [list(i) for i in rep if (rep[i]['W_larger_than_I3'], rep[i]['W_is_I3']) != (orig[i]['W_larger_than_I3'], orig[i]['W_is_I3'])]
    dext = max(abs(rep[i]['max_ext'] - orig[i]['max_ext']) for i in rep)
    ddir = max(abs(a['ext'] - b['ext']) for i in rep for a, b in zip(rep[i]['directions'], orig[i]['directions']))
    out['rerun'] = {'n': len(rep), 'flag_mismatches': flag_mis, 'max_abs_diff_max_ext': dext,
                    'max_abs_diff_any_direction_ext': ddir,
                    'all_converged': all(rep[i]['all_converged'] for i in rep)}
full = load('full_all.jsonl')
full.update({k: v for k, v in load('full_all_rev.jsonl').items() if k not in full})
if full:
    rows = []
    for i, f in full.items():
        o = orig[i]
        d = [fd['ext'] - od['ext'] for fd, od in zip(f['dirs'], o['directions'])]
        rows.append({'idx': list(i), 'label_E2': lab[i], 'max_ext_E2': o['max_ext'], 'max_ext_full': f['max_ext'],
                     'scs_max_ext': f.get('scs_max_ext'), 'max_dir_diff_full_minus_E2': max(d, key=abs),
                     'statuses': sorted(set(x['status'] for x in f['dirs'])), 'I3_worst_dist': f['I3_worst_dist']})
    big = [r for r in rows if r['label_E2'] == 'larger']
    out['full_sdp'] = {
        'n': len(rows),
        'larger_min_max_ext_full': min((r['max_ext_full'] for r in big), default=None),
        'larger_max_max_ext_full': max((r['max_ext_full'] for r in big), default=None),
        'I3_rows': [r for r in rows if r['label_E2'] == 'I3'],
        'ambiguous_rows': [r for r in rows if r['label_E2'] == 'ambiguous'],
        'max_abs_dir_diff_larger': max((abs(r['max_dir_diff_full_minus_E2']) for r in big), default=None),
        'worst_dir_diff_rows': sorted(rows, key=lambda r: -abs(r['max_dir_diff_full_minus_E2']))[:5],
        'non_solved_status_rows': [r for r in rows if any(s != 'Solved' for s in r['statuses'])],
        'I3_not_in_W_rows': [r for r in rows if r['I3_worst_dist'] > 1e-8],
        'label_vs_full': {}}
    for r in rows:
        cls = 'larger(>1e-3)' if r['max_ext_full'] > 1e-3 else ('I3(<1e-6)' if r['max_ext_full'] < 1e-6 else 'small(1e-6..1e-3)')
        k = r['label_E2'] + ' -> ' + cls
        out['full_sdp']['label_vs_full'][k] = out['full_sdp']['label_vs_full'].get(k, 0) + 1
wit = load('witness_check.jsonl')
if wit:
    wr = []
    for i, w in wit.items():
        dd = [d for d in w['dirs'] if d['ext'] > 1e-3]
        wr.append({'idx': list(i), 'label_E2': lab[i],
                   'worst_dist_over_maximisers_ext_gt_1e-3': max((d['worst_dist'] for d in dd), default=None),
                   'worst_dist_all_maximisers': max(d['worst_dist'] for d in w['dirs']),
                   'max_abs_trDG_minus_ext': max(abs(d['trDG'] - d['ext']) for d in w['dirs']),
                   'scan': {str(s['t']): s['worst_dist'] for s in w.get('witness', {}).get('radial_scan', [])},
                   'schmidt': (w['witness']['s1_lt_s2_plus_s3'], w['witness']['s1_le_26_s3'], w['witness']['s1_over_s3']) if 'witness' in w else None})
    big = [r for r in wr if r['label_E2'] == 'larger']
    out['witness'] = {
        'n': len(wr),
        'larger_worst_dist_at_maximisers_ext_gt_1e-3': max((r['worst_dist_over_maximisers_ext_gt_1e-3'] or 0) for r in big) if big else None,
        'larger_worst_dist_at_witness_t1': max(r['scan'].get('1.0', 0) for r in big) if big else None,
        'larger_worst_dist_at_t0.5': max(r['scan'].get('0.5', 0) for r in big) if big else None,
        'larger_min_dist_at_t1.1': min(r['scan'].get('1.1', 0) for r in big) if big else None,
        'larger_min_dist_at_t1.5': min(r['scan'].get('1.5', 0) for r in big) if big else None,
        'n_larger_with_t1.1_violation_gt_1e-6': sum(1 for r in big if r['scan'].get('1.1', 0) > 1e-6),
        'max_abs_trDG_minus_ext': max(r['max_abs_trDG_minus_ext'] for r in wr),
        'schmidt_all_ok': all(r['schmidt'][0] and r['schmidt'][1] for r in big),
        'max_s1_over_s3': max(r['schmidt'][2] for r in big) if big else None,
        'worst_rows': sorted(big, key=lambda r: -(r['scan'].get('1.0', 0)))[:5]}
json.dump(out, open(os.path.join(HERE, 'compare.json'), 'w'), indent=1)
print(json.dumps(out, indent=1)[:6000])
