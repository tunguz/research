"""Independent check of 'the largest single-POVM-excludable word set at G = I
has 144 words' (no symmetry, no certificate branching):
 (1) enumerate ALL closed word sets T = T_of(E) with |T| >= K (default 145)
     by breadth-first intersection with generator masks;
 (2) the inclusion-minimal ones (every proper closed subset has < K words)
     form an antichain; a feasible T with |T| >= K would contain a feasible
     minimal one, so it suffices that every minimal one is infeasible;
 (3) decide each minimal T by the dual SOCP of indep.Geo.decide (I in cone(E_of(T))?).
 (4) positive side: 4 Alice rays from 4 bases forming a weighted tight frame,
     weights solved by least squares and checked, |T| counted.
Numerical.  Usage: indep_max144.py [K] [cap]"""
import itertools
import json
import sys
import time
from collections import Counter

import numpy as np

import indep

if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 145
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 4_000_000
    t0 = time.time()
    geo = indep.Geo(indep.alice_bases())
    nb = geo.nb
    ALL = (1 << nb) - 1
    masks = geo.masks
    fam = {ALL}
    frontier = [ALL]
    capped = False
    level = 0
    while frontier:
        nxt = []
        for T in frontier:
            for m in masks:
                T2 = T & m
                if T2 != T and T2.bit_count() >= K and T2 not in fam:
                    fam.add(T2)
                    nxt.append(T2)
        level += 1
        print('level %d: new %d total %d %.0fs' % (level, len(nxt), len(fam), time.time() - t0), flush=True)
        frontier = nxt
        if len(fam) > cap:
            capped = True
            print('CAP reached; enumeration incomplete', flush=True)
            break
    mins = [T for T in fam if all((T & m) == T or (T & m).bit_count() < K for m in masks)]
    print('closed sets >= %d: %d; minimal: %d; size hist %s; %.0fs' % (
        K, len(fam), len(mins), sorted(Counter(T.bit_count() for T in mins).items()), time.time() - t0), flush=True)
    res = Counter()
    worst = []
    feas_found = []
    for i, T in enumerate(mins):
        E = geo.E_of(T)
        v, val, info = geo.decide(E)
        res[str(v)] += 1
        worst.append((val, T.bit_count(), info['min_constraint']))
        if v is not False:
            feas_found.append({'T': hex(T), 'size': T.bit_count(), 'verdict': str(v), 'value': val, 'info': info,
                               'primal': geo.primal(E)})
            print('NOT CERTIFIED INFEASIBLE:', feas_found[-1], flush=True)
    worst.sort(reverse=True)
    print('decisions on minimal sets:', dict(res), '; closest to feasible (value, size, minconstraint):', worst[:5], flush=True)
    # positive side: tight frames of 4 Alice rays from 4 different bases
    frames = []
    rays = geo.rays
    for quad in itertools.combinations(range(len(rays)), 4):
        xs = [rays[q][0] for q in quad]
        if len(set(xs)) < 4:
            continue
        vs = [rays[q][2] for q in quad]
        A = np.array([np.outer(v, v.conj()).reshape(-1) for v in vs]).T      # 9 x 4 complex
        Ar = np.vstack([A.real, A.imag])
        b = np.concatenate([np.eye(3).reshape(-1).real, np.zeros(9)])
        c, *_ = np.linalg.lstsq(Ar, b, rcond=None)
        resid = np.abs(Ar @ c - b).max()
        if resid < 1e-10 and c.min() > 1e-9:
            # line indices of these rays in geo.lines
            T = ALL
            for v in vs:
                li = [g for g in range(geo.nl) if indep.same_line(geo.lines[g], v)]
                assert len(li) == 1
                T &= masks[li[0]]
            frames.append({'rays': [list(rays[q][:2]) for q in quad], 'weights': c.tolist(), 'resid': float(resid),
                           'size': T.bit_count()})
    print('weighted tight frames from 4 Alice rays of 4 bases: %d; sizes %s; example %s' % (
        len(frames), sorted(Counter(f['size'] for f in frames).items()), frames[0] if frames else None), flush=True)
    json.dump({'K': K, 'n_closed_ge_K': len(fam), 'capped': capped, 'n_minimal': len(mins),
               'minimal_size_hist': sorted(Counter(T.bit_count() for T in mins).items()),
               'decisions': dict(res), 'closest_to_feasible': worst[:20], 'not_certified': feas_found,
               'tight_frames': frames, 'time_s': time.time() - t0}, open('indep_max144_K%d.json' % K, 'w'))
    print('done %.0fs' % (time.time() - t0))
