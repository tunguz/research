#!/usr/bin/env python3
"""Assemble results.json for verifier C4-stress from compare.json,
crosscheck_N.json, controls_dead.json and ambig_probe.json."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))


def ld(fn):
    p = os.path.join(HERE, fn)
    return json.load(open(p)) if os.path.exists(p) else None


def interior_summary():
    p = os.path.join(HERE, 'interior_recheck.jsonl')
    if not os.path.exists(p):
        return None
    rows = [json.loads(l) for l in open(p)]
    out = {'n_orbits': len(rows)}
    for t in (0.9, 1.0):
        v = [[q for q in r['points'] if q['t'] == t][0] for r in rows]
        out['t=%s' % t] = {'max_worst_bound': max(q['worst_bound'] for q in v),
                           'n_orbits_worst_gt_1e-8': sum(q['worst_bound'] > 1e-8 for q in v)}
    out['witness_dist_from_I3_range'] = [min(r['dist_from_I3_witness'] for r in rows), max(r['dist_from_I3_witness'] for r in rows)]
    return out


res = {'claim': 'C4 (track E2): W for the 143 orbits alive at G = I: 131 clearly larger than {I/3} '
                '(support values 0.03-0.16), 2 ambiguous at the 1e-5 level, 10 with W = {I/3}',
       'label': 'numerical verification (re-run + independent primal oracle + relaxation-free SDP, Clarabel and SCS)',
       'verdict': {'refuted': False, 'overstated': False,
                   'summary': 'All three W classes reproduced and independently confirmed numerically; '
                              'the 1.5e-5 extents of the two ambiguous orbits are relaxation-solver tolerance artefacts '
                              '(sqrt(tol) scaling, 1.4e-7 / 3.0e-7 at tol 1e-10, i.e. at the noise floor), first-order '
                              'test inconclusive for them (tangential contact): evidence leans to W = {I/3} but undecided.'},
       'compare': ld('compare.json'), 'crosscheck_trackN': ld('crosscheck_N.json'),
       'controls_dead_at_I': ld('controls_dead.json'), 'ambiguity_and_first_order_probe': ld('ambig_probe.json'),
       'first_order_rigidity_I3_and_ambiguous': ({k: {kk: vv for kk, vv in v.items() if kk != 'dirs'} for k, v in ld('tangent_I3.json').items()} if ld('tangent_I3.json') else None),
       'I3_membership_recheck': ld('i3_recheck.json'),
       'interior_recheck_summary': interior_summary(),
       'files': sorted(f for f in os.listdir(HERE) if f.endswith(('.py', '.jsonl', '.json', '.log')))}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print('written', len(json.dumps(res)))
