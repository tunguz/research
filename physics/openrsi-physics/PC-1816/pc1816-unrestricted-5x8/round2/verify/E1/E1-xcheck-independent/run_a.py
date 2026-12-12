"""(a) Independent re-check of the min6 family: enumerate (own code) all closed
subsets (intersections of generator masks) of the 72-word set S72 = orbits of
(0,0,0,0,0,2), (0,0,0,1,0,0), (0,0,0,1,0,2) with >= 6 words, keep the
inclusion-minimal ones, count their orbits under the independently computed
36-element symmetry group, and decide feasibility of EVERY minimal set (not
only orbit representatives) with the LP/cutting-plane oracle + exact
certificates (oracle.py)."""
import os
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import json
import sys
import time
from collections import Counter

import geom
import oracle
import sym


def main():
    t0 = time.time()
    G = geom.Geo()
    sg = json.load(open('sym_group.json'))
    wps = sg['word_perms']
    orbs = sg['orbits']
    seen = {}
    for k, o in enumerate(orbs):
        for w in o:
            seen[w] = k
    reps = [(0, 0, 0, 0, 0, 2), (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 0, 2)]
    S = sorted(set(w for r in reps for w in orbs[seen[G.widx[r]]]))
    assert len(S) == 72
    loc = {w: i for i, w in enumerate(S)}
    full = (1 << 72) - 1

    def to_loc(m):
        out = 0
        for w in S:
            if (m >> w) & 1:
                out |= 1 << loc[w]
        return out

    K = 6
    lm = set()
    for m in G.masks:
        x = to_loc(m)
        if x != full and x.bit_count() >= K:
            lm.add(x)
    lm = sorted(lm)
    print('S72 ok; useful restricted masks', len(lm), flush=True)
    fam = {full}
    frontier = [full]
    minimal = []
    level = 0
    while frontier:
        nxt = []
        for T in frontier:
            child = False
            for m in lm:
                T2 = T & m
                if T2 != T and T2.bit_count() >= K:
                    child = True
                    if T2 not in fam:
                        fam.add(T2)
                        nxt.append(T2)
            if not child:
                minimal.append(T)
        level += 1
        print('  level %d: closed so far %d, minimal so far %d, next frontier %d  %.0fs'
              % (level, len(fam), len(minimal), len(nxt), time.time() - t0), flush=True)
        frontier = nxt
    n_closed = len(fam)
    del fam
    hist = sorted(Counter(T.bit_count() for T in minimal).items())
    print('closed sets with >= %d words: %d; minimal: %d; size hist %s  %.0fs'
          % (K, n_closed, len(minimal), hist, time.time() - t0), flush=True)
    # orbits under the 36-element group (S72 is a union of orbits)
    lperm = [[loc[wp[w]] for w in S] for wp in wps]
    canon = set()
    for T in minimal:
        bl = [i for i in range(72) if (T >> i) & 1]
        best = None
        for lp in lperm:
            x = 0
            for i in bl:
                x |= 1 << lp[i]
            if best is None or x < best:
                best = x
        canon.add(best)
    print('orbit representatives of minimal sets: %d  %.0fs' % (len(canon), time.time() - t0), flush=True)
    # eligible generator sets
    byE = {}
    for T in minimal:
        gm = 0
        for i in range(72):
            if (T >> i) & 1:
                gm |= 1 << S[i]
        E = G.elig(gm)
        byE.setdefault(E, []).append(T)
    print('distinct eligible-generator sets E: %d' % len(byE), flush=True)
    O = oracle.Oracle(G)
    res = Counter()
    bad = []
    # orbit representatives (first minimal set met in each orbit) are decided
    # first, then every other minimal set
    repE = []
    seen_c = set()
    for T in minimal:
        bl = [i for i in range(72) if (T >> i) & 1]
        best = min(sum(1 << lp[i] for i in bl) for lp in lperm)
        if best not in seen_c:
            seen_c.add(best)
            gm = 0
            for i in bl:
                gm |= 1 << S[i]
            repE.append(G.elig(gm))
    repset = set(repE)
    Es = repE + sorted((e for e in byE if e not in repset), key=lambda e: -e.bit_count())
    assert len(Es) == len(byE)
    rep_done = None
    for i, E in enumerate(Es):
        st, d = O.decide(E)
        res[st] += 1
        if st != 'infeasible-exact':
            bad.append({'E': hex(E), 'status': st, 'd': d, 'n_sets': len(byE[E]),
                        'example_set_local': hex(byE[E][0])})
        if i + 1 == len(repE):
            rep_done = dict(res)
            print('  ORBIT REPS DONE (%d): %s  %.0fs' % (len(repE), dict(res), time.time() - t0), flush=True)
            json.dump({'orbit_reps_tested': len(repE), 'outcomes': dict(res), 'not_certified': bad,
                       'oracle_stats': O.stats}, open('res_a_min6_reps_checkpoint.json', 'w'), indent=1)
        if (i + 1) % 20000 == 0:
            print('  decided %d/%d: %s  stats %s  %.0fs' % (i + 1, len(Es), dict(res), O.stats, time.time() - t0),
                  flush=True)
    n_sets_infeasible = sum(len(byE[E]) for E in Es if O.cache[E][0] == 'infeasible-exact')
    print('RESULT (a): minimal sets %d (orbit reps %d), distinct E %d, outcome per E %s, '
          'minimal sets exactly certified infeasible %d, oracle stats %s, %.0fs'
          % (len(minimal), len(canon), len(Es), dict(res), n_sets_infeasible, O.stats, time.time() - t0), flush=True)
    json.dump({'family': 'minimal closed subsets with >= 6 words of S72',
               'S72_words': S, 'n_closed_ge6': n_closed, 'n_minimal': len(minimal),
               'minimal_size_hist': hist, 'n_orbit_reps': len(canon), 'n_distinct_E': len(Es),
               'outcome_per_E': dict(res), 'outcome_orbit_reps': rep_done, 'n_minimal_certified_infeasible_exact': n_sets_infeasible,
               'not_certified': bad, 'oracle_stats': O.stats, 'n_certificates': len(O.certs),
               'seconds': time.time() - t0},
              open('res_a_min6.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
