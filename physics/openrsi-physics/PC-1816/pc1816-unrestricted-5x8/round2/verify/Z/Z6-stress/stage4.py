#!/usr/bin/env python3
"""Z6 stress check, stage 4: rounding-free version of the 'new vs round one' comparison.

Rounding the pair overlaps to 6 decimals (as in stage 2/3 and in the track's dedup.py) can split
equal values that sit on a rounding tie (e.g. j/256 with j = 2 mod 4, possible for k = 16 seeds).
Here every round-one configuration with 7 distinct bases (all 'alice' JSON configs under attack/,
round2/, search/, followup/, nonmax/ except Z6c names, plus all 644 E57 seven-subset orbit reps and
the 184 evaluated ones) is compared with every class rep (new and old) by the sorted vector of
cross-basis |<a,b>|^2 with an absolute tolerance of 1e-8, and the own unitary search is run on every
pair whose vectors agree.  Also: exact count of tie-prone overlap values among the Z6c reps.
Writes stage4.json.
"""
import glob
import json
import os
import pickle
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qex as Q  # noqa: E402
import stage1 as S1  # noqa: E402
import stage2 as S2  # noqa: E402

ROOT = S1.ROOT


def vec(al):
    R = [(i, v) for i, B in enumerate(al) for v in B]
    return np.array(sorted(abs(np.vdot(R[x][1], R[y][1])) ** 2
                           for x in range(len(R)) for y in range(x + 1, len(R)) if R[x][0] != R[y][0]))


def main():
    t0 = time.time()
    ex = pickle.load(open(os.path.join(HERE, 'z6c_exact.pkl'), 'rb'))
    cls = json.load(open(os.path.join(S1.PC, 'data', 'z6c_classes.json')))
    num = {nm: [[Q.to_np(r) for r in B] for B in d['al']] for nm, d in ex.items()}
    reps7 = [c for c in cls if ex[c['rep']]['m'] == 7]
    exact_vec = {}
    ties = {}
    for c in reps7:
        inv = S1.invariants([frozenset(B) for B in ex[c['rep']]['al']])
        exact_vec[c['class']] = np.array([float(x) for x in inv['pairs']])
        nt = 0
        for x in set(inv['pairs']):
            y = x * 10 ** 6
            if (y - Fr(1, 2)).denominator == 1:   # fractional part exactly 1/2 -> rounding tie
                nt += 1
        if nt:
            ties[c['rep']] = nt
    print('m=7 class reps', len(reps7), 'reps with rounding-tie overlap values:', len(ties), list(ties.items())[:10], flush=True)
    # collect round-one m=7 configurations
    pool = []
    files = sorted(set(glob.glob(os.path.join(ROOT, 'attack', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'round2', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'search', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'followup', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'nonmax', '**', '*.json'), recursive=True)))
    files = [f for f in files if HERE not in f and os.path.getsize(f) < 60_000_000]
    for f in files:
        try:
            d = json.load(open(f))
        except Exception:
            continue
        items = []
        if isinstance(d, list):
            items = [x for x in d if isinstance(x, dict) and 'alice' in x]
        elif isinstance(d, dict):
            if 'alice' in d:
                items = [d]
            else:
                for v in d.values():
                    if isinstance(v, list):
                        items += [x for x in v if isinstance(x, dict) and 'alice' in x]
        for x in items:
            nm = str(x.get('name', '?'))
            if ':Z6c_' in nm:
                continue
            try:
                A = S2.dedup_bases([[np.array([complex(*z) for z in v]) for v in X] for X in x['alice']])
            except Exception:
                continue
            if len(A) == 7:
                pool.append((os.path.relpath(f, ROOT) + '::' + nm, A))
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS  # noqa: E402
    LS.init('e57')
    r7 = json.load(open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_seven_reps.json')))
    ev7 = [tuple(json.loads(l)['idx']) for l in open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_seven.jsonl'))]
    for idx in sorted(set([tuple(x) for x in r7['reps']] + ev7)):
        A = S2.dedup_bases([[LS.RAYS[i] for i in LS.BASES[b]] for b in idx])
        pool.append(('e57' + str(list(idx)), A))
    print('round-one m=7 configurations in pool', len(pool), '%.1fs' % (time.time() - t0), flush=True)
    close = []
    mind = []
    for nm, A in pool:
        v = vec(A)
        best = None
        for c in reps7:
            w = exact_vec[c['class']]
            if len(w) != len(v):
                continue
            d = float(np.max(np.abs(w - v)))
            if best is None or d < best[0]:
                best = (d, c['class'])
            if d < 1e-8:
                u = S2.unitary_search(num[c['rep']], A)
                close.append({'round1': nm, 'class': c['class'], 'rep': c['rep'],
                              'new': not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv'],
                              'unitary_equiv': u is not None})
        mind.append((best[0] if best else None, nm, best[1] if best else None))
    mind.sort(key=lambda t: (t[0] is None, t[0]))
    print('pairs with equal overlap vectors (tol 1e-8):', len(close), flush=True)
    for x in close[:40]:
        print('  ', x, flush=True)
    print('smallest distances to any m=7 class rep:', mind[:8], flush=True)
    newhits = [x for x in close if x['new'] and x['unitary_equiv']]
    out = {'m7_reps': len(reps7), 'reps_with_tie_values': ties, 'pool_size': len(pool), 'close_pairs': close,
           'new_class_equivalences_found': newhits, 'smallest_distances': mind[:20]}
    json.dump(out, open(os.path.join(HERE, 'stage4.json'), 'w'), indent=1, default=str)
    print('new-class equivalences with round-one configurations:', len(newhits), 'done %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
