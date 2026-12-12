"""Regenerate (oracle.py) and save the exact certificates for all three
infeasible families, together with the families themselves, so that
check_certs.py can re-verify everything standalone.
Output: families.json (word-index lists), certs_all.json (integer H over
Z[sqrt(-3)] with common denominator DEN)."""
import os
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import itertools
import json
import time

import geom
import oracle

TRACK = '../../../e57/unresolved/'


def main():
    t0 = time.time()
    G = geom.Geo()
    sg = json.load(open('sym_group.json'))
    orbs = sg['orbits']
    seen = {w: k for k, o in enumerate(orbs) for w in o}
    S = sorted(set(w for r in [(0, 0, 0, 0, 0, 2), (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 0, 2)]
                   for w in orbs[seen[G.widx[r]]]))
    # minimal closed >= 6 subsets of S (same BFS as run_a.py, global word bits)
    Sm = sum(1 << w for w in S)
    masks = sorted(set(m & Sm for m in G.masks if (m & Sm) != Sm and (m & Sm).bit_count() >= 6))
    fam, frontier, minimal = {Sm}, [Sm], []
    while frontier:
        nxt = []
        for T in frontier:
            child = False
            for m in masks:
                T2 = T & m
                if T2 != T and T2.bit_count() >= 6:
                    child = True
                    if T2 not in fam:
                        fam.add(T2)
                        nxt.append(T2)
            if not child:
                minimal.append(T)
        frontier = nxt
    del fam
    cl = json.load(open(TRACK + 'clique.json'))['clique']
    clique_pairs = [[a, b] for a, b in itertools.combinations(cl, 2)]
    d = json.load(open(TRACK + 'cert_P435.json'))
    res_bcd = None
    P = [G.widx[tuple(w)] for w in d['test_set']]
    p435_pairs = [[P[i], P[j]] for i, j in d['incompatible_pairs']]
    # heavy triples: re-derive exactly as in run_bcd.py
    wts, U = d['weights'], d['U']
    listed = set((min(i, j), max(i, j)) for i, j in d['incompatible_pairs'])
    n = len(P)
    adj = [[i != j and (min(i, j), max(i, j)) not in listed for j in range(n)] for i in range(n)]
    heavy = []

    def ext(K, wK, cand):
        for idx, v in enumerate(cand):
            K2, w2 = K + [v], wK + wts[v]
            if w2 > U:
                if all(w2 - wts[k] <= U for k in K2):
                    heavy.append([P[k] for k in K2])
                continue
            ext(K2, w2, [u for u in cand[idx + 1:] if adj[v][u]])
    ext([], 0, list(range(n)))
    fams = {'min6': [[w for w in range(G.nw) if (T >> w) & 1] for T in minimal],
            'clique_pairs': clique_pairs, 'p435_pairs': p435_pairs, 'p435_heavy': heavy}
    print({k: len(v) for k, v in fams.items()}, '%.0fs' % (time.time() - t0), flush=True)
    O = oracle.Oracle(G)
    bad = 0
    for k, sets in fams.items():
        for s in sets:
            st, _ = O.decide(G.elig(sum(1 << w for w in s)))
            bad += st != 'infeasible-exact'
    print('certificates %d, sets not certified %d  %.0fs' % (len(O.certs), bad, time.time() - t0), flush=True)
    json.dump(fams, open('families.json', 'w'))
    json.dump({'den': oracle.DEN, 'format': 'H[i][j] = (x, q) meaning (x + q*sqrt(-3))/den',
               'certs': [Hx for ok, Hx in O.certs]}, open('certs_all.json', 'w'))


if __name__ == '__main__':
    main()
