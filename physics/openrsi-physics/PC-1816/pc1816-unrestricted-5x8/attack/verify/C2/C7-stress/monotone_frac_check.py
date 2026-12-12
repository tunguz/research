#!/usr/bin/env python3
"""Monotonicity cross-check with FRACTIONAL upper bounds.
frac(S) <= frac(S') for S' subset S (every POVM excluding a word w' of S'
excludes all three extensions (w', o) of it).  The restricted-master LP value
'lp_upper' of the track's six-basis column-generation runs
(results/cg_e57_six.jsonl) is an upper bound on frac(S') when its columns are
genuine POVM columns, i.e. when the run was NOT seeded with conservative
(unrealizable) masks and no word of S' is dead (then every singleton column
is attainable).  So a valid stored lower bound must satisfy
     lb(S) <= min_{S' subset S, valid} lp_upper(S').
Dead 6-orbits (dead_list.txt, exact_dead_words.json, hard_e57_six.jsonl with
unexcludable words) are skipped."""
import itertools, json, os, sys
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    from common import LS, OS
    LS.init('e57')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 6)
    def canon(S):
        imgs = np.sort(perms[:, list(S)], axis=1)
        return min(tuple(int(t) for t in row) for row in imgs)
    R = os.path.join(SURV, 'results')
    dead = set()
    for tok in open(os.path.join(R, 'dead_list.txt')).read().split():
        dead.add(canon(tuple(int(t) for t in tok.split(','))))
    for d in json.load(open(os.path.join(R, 'exact_dead_words.json'))):
        if len(d['idx']) == 6:
            dead.add(canon(tuple(d['idx'])))
    for l in open(os.path.join(R, 'hard_e57_six.jsonl')):
        r = json.loads(l)
        if r.get('unexcludable_words'):
            dead.add(canon(tuple(r['idx'])))
    ub6 = {}
    skipped_cons = 0
    for l in open(os.path.join(R, 'cg_e57_six.jsonl')):
        r = json.loads(l)
        if r.get('err') or r.get('lp_upper') is None:
            continue
        if r.get('init_conservative'):
            skipped_cons += 1
            continue
        c = canon(tuple(r['idx']))
        if c in dead:
            continue
        ub6[c] = min(ub6.get(c, np.inf), r['lp_upper'])
    recs = [json.loads(l) for l in open(os.path.join(R, 'e57_seven.jsonl'))]
    rows = []; viol = []
    for r in recs:
        S = tuple(r['idx'])
        best = np.inf; src = None
        for Sp in itertools.combinations(S, 6):
            c = canon(Sp)
            if c in ub6 and ub6[c] < best:
                best, src = ub6[c], c
        row = {'idx': list(S), 'lb': r['lb'], 'ub_six_lp_upper': (None if best == np.inf else best), 'src': src}
        rows.append(row)
        if best < np.inf and r['lb'] > best + 1e-6:
            viol.append(row)
    withub = [x for x in rows if x['ub_six_lp_upper'] is not None]
    out = {'n_dead_six_orbits': len(dead), 'n_six_with_valid_ub': len(ub6), 'skipped_conservative_seeded': skipped_cons,
           'n_records': len(recs), 'n_records_with_ub': len(withub), 'violations': viol,
           'tightest': sorted(withub, key=lambda x: x['ub_six_lp_upper'] - x['lb'])[:12]}
    json.dump({'summary': out, 'rows': rows}, open(os.path.join(HERE, 'results', 'monotone_frac_check.json'), 'w'), indent=1, default=str)
    print(json.dumps(out, indent=1, default=str))

if __name__ == '__main__':
    main()
