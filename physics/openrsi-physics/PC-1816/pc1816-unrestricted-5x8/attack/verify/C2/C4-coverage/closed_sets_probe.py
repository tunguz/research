#!/usr/bin/env python3
"""Exact-enumeration replacement for the incomplete B&B ('largest single-POVM
excludable subset of S').  A maximum excludable subset T* of S is closed:
T* = S & cl(E(T*)), where E(T) = generators (special lines / Alice planes)
killing every word of T.  Closed sets of size >= t are intersections of the
generator kill-sets S_g = S & mask(g) with |S_g| >= t.  We enumerate all such
intersections (size >= t), and test each with
  * the independent dual certificate of verify_c4.Geo (non-excludable), and
  * the independent primal of cegar_controls.primal_feasible (excludable).
Usage: closed_sets_probe.py IDX(comma) PARTIAL_INDEX T_MIN
Prints the largest excludable closed set found and whether every larger
closed set is certified non-excludable."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time
import warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, HERE)
from verify_c4 import Geo, alice_of          # noqa: E402
from cegar_controls import primal_feasible   # noqa: E402


def main():
    idx = [int(t) for t in sys.argv[1].split(',')]
    pi = int(sys.argv[2])
    tmin = int(sys.argv[3])
    rec = None
    for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl')):
        r = json.loads(l)
        if r['idx'] == idx:
            rec = r
    p = rec['partial'][pi]
    S = p['S']
    G = Geo(alice_of(idx))
    t0 = time.time()
    # kill sets over S (bitmask over positions in S)
    ks = []
    for q, inc in enumerate(G.line_slots):
        m = 0
        for k, w in enumerate(S):
            if inc & set(G.word_slots(G.words[w])):
                m |= 1 << k
        ks.append(m)
    for c in range(len(G.reps)):
        m = 0
        for k, w in enumerate(S):
            if c in set(G.cls[s] for s in G.word_slots(G.words[w])):
                m |= 1 << k
        ks.append(m)
    pc = lambda x: bin(x).count('1')
    big = sorted(set(m for m in ks if pc(m) >= tmin), key=pc, reverse=True)
    closed = set(big)
    frontier = set(big)
    while frontier:
        new = set()
        for a in frontier:
            for b in big:
                c = a & b
                if pc(c) >= tmin and c not in closed:
                    new.add(c)
        closed |= new
        frontier = new
    closed = sorted(closed, key=pc, reverse=True)
    best = None
    n_cert = 0
    unresolved = []
    for T in closed:
        Tw = [S[k] for k in range(len(S)) if (T >> k) & 1]
        d = G.dual_cert(Tw)
        if d['ok']:
            n_cert += 1
            continue
        pr = primal_feasible(G, Tw)
        if pr.get('feasible') and pr.get('residual_after_clipping', 1) < 1e-6:
            best = (len(Tw), Tw, pr)
            break
        unresolved.append((len(Tw), d.get('trace_repaired'), pr))
    out = {'idx': idx, 'partial_index': pi, 'survivors': len(S), 'reported_largest': p['largest_excludable'],
           'reported_bb_complete': p['bb_complete'], 't_min': tmin, 'n_big_generators': len(big),
           'n_closed_sets_ge_tmin': len(closed), 'n_certified_non_excludable_before_first_excludable': n_cert,
           'largest_excludable_found': (best[0] if best else None), 'excludable_T': (best[1] if best else None),
           'primal': (best[2] if best else None), 'unresolved': unresolved[:5], 'time': time.time() - t0}
    fn = os.path.join(HERE, 'closed_probe_%s_%d.json' % ('-'.join(map(str, idx)), pi))
    json.dump(out, open(fn, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'excludable_T'}), flush=True)


if __name__ == '__main__':
    main()
