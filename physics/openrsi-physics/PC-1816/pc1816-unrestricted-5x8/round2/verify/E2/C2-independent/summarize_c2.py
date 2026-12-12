#!/usr/bin/env python3
"""Assemble results.json for the C2 verification from the JSON outputs."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SEVEN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven'


def main():
    ver = json.load(open(os.path.join(HERE, 'verify_all.json')))['summary']
    orb = json.load(open(os.path.join(HERE, 'orbits_bookkeeping.json')))
    neg = json.load(open(os.path.join(HERE, 'negctrl_c2.json')))['summary']
    res = json.load(open(os.path.join(SEVEN, 'results.json')))
    eq = set(map(tuple, res['W_equal_I3']))
    amb = set(tuple(x[0]) for x in res['W_ambiguous_1e-5'])
    larger = set(map(tuple, res['W_larger_than_I3']))
    track_ext = {}
    for l in open(os.path.join(SEVEN, 'results', 'wset7.jsonl')):
        r = json.loads(l)
        track_ext[tuple(r['idx'])] = max(d['ext'] for d in r['directions'])
    W = {}
    for f in ('wcheck_a.jsonl', 'wcheck_b.jsonl'):
        p = os.path.join(HERE, f)
        if os.path.exists(p):
            for l in open(p):
                r = json.loads(l)
                W[tuple(r['idx'])] = r
    wrows = []
    for idx, r in sorted(W.items()):
        lab = 'W=I/3' if idx in eq else 'ambiguous' if idx in amb else 'W>I/3' if idx in larger else '?'
        wrows.append({'idx': list(idx), 'track_label': lab, 'my_max_extent': r['max_extent'],
                      'track_max_ext': track_ext.get(idx), 'statuses': r['statuses']})

    def rng(lab):
        v = [x['my_max_extent'] for x in wrows if x['track_label'] == lab and x['my_max_extent'] is not None]
        return [min(v), max(v), len(v)] if v else None
    out = {
        'claim': 'C2 (track E2): 97 of the 143 orbits alive at G = I admit no 7x6 game at any shared state',
        'exact_recheck': {
            'method': 'own exact verifier verify_c2.py: Z[w]/Q(w) pair arithmetic, own exact E57 rays and bases, '
                      '2x2 compression on explicit basis of a-perp, Cauchy-Schwarz parallel test, '
                      'characteristic-polynomial positivity for -(H0 + sum H_w)',
            'per_file': ver['per_file'], 'verified_total': ver['verified_total'],
            'verified_distinct_idx': ver['verified_distinct_idx'], 'failed': ver['failed'],
            'multiplier_matrices_per_pair_range': ver['nwords_range'],
            'min_float_eig_of_minus_sum': ver['min_eig_negsum_min'],
            'library_crosscheck': ver['library'], 'label': 'exact'},
        'bookkeeping': orb,
        'negative_and_boundary_controls': {k: neg[k] for k in neg if k != 'reasons'},
        'negative_controls_note': 'the 2 accepted gross mutants change the word of a multiplier that is ~1e-6 I '
                                  '(globally PSD), so the mutated certificates are still mathematically valid',
        'sympy_spotcheck_condition_c': json.load(open(os.path.join(HERE, 'sympy_spotcheck.json'))),
        'W_breakdown_numerical': {
            'method': 'own SOCP (all 2187 words at once, Clarabel), support function in 16 directions +-GellMann/sqrt2',
            'n_checked': len(wrows),
            'my_max_extent_range_by_track_label': {lab: rng(lab) for lab in ('W=I/3', 'ambiguous', 'W>I/3')},
            'rows': wrows, 'label': 'numerical'},
    }
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out['W_breakdown_numerical'].items() if k != 'rows'}, indent=1))


if __name__ == '__main__':
    main()
