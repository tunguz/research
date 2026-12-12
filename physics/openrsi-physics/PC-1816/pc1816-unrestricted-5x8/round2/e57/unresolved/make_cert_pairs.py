#!/usr/bin/env python3
"""Build a pair-type certificate (Part III of verify_e1.py) for a weighted
test set: exact certificates that the listed pairs of test words are not
jointly excludable by one Bob POVM at G = I.  The verifier then checks that
every clique of the remaining ('possibly compatible') pairs has weight <= U.
Default: orbits 0, 2, 4, 5 with weights 1, 5, 6, 1 (total 252) and U = 6,
the optimum of the symmetric pair relaxation (fclique.py) -> bound 42.
Usage: make_cert_pairs.py [out.json]"""
import itertools
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core            # noqa: E402
import verify_e1 as V  # noqa: E402
from make_cert_I import BASES, rationalize  # noqa: E402


def main(out, wmap={0: 1, 2: 5, 4: 6, 5: 1}, U=6):
    t0 = time.time()
    eng = core.Engine()
    cfg = V.build(BASES)
    gens = cfg['gens']
    emap = {m: i for i, m in enumerate(eng.masks)}
    ex2en = [emap[g[2]] for g in gens]
    words = sorted(w for o in wmap for w in eng.orbits[o])
    weights = [wmap[eng.worb[w]] for w in words]
    S = [list(eng.C.words[w]) for w in words]
    widx = cfg['widx']
    xs = [widx[tuple(s)] for s in S]
    certs, oks = [], []
    pairs = []
    nsdp = nrank = 0
    for i, j in itertools.combinations(range(len(S)), 2):
        a, b = xs[i], xs[j]
        E = [g for g in range(len(gens)) if (gens[g][2] >> a) & 1 and (gens[g][2] >> b) & 1]
        Emask = sum(1 << g for g in E)
        if any((Emask & ~o) == 0 for o in oks):
            pairs.append([i, j])
            continue
        vecs = [v for g in E for v in gens[g][1]]
        if V.spans_at_most_plane(vecs):
            nrank += 1
            pairs.append([i, j])
            continue
        Een = sum(1 << ex2en[g] for g in E)
        st, info = eng.sdp(Een)
        nsdp += 1
        if st is not False:
            continue                     # (numerically) compatible pair: no claim
        rb = eng.robustify(info, Een)
        if rb is None:
            continue                     # not robustly certified: no claim (conservative)
        h = rationalize(rb[1])
        okx = V.ok_mask(V.hermitian(h), gens)
        if (Emask & ~okx) != 0 or h[0] + h[1] + h[2] >= 0:
            continue
        certs.append(h)
        oks.append(okx)
        pairs.append([i, j])
    # minimal heavy cliques of the remaining ('possibly compatible') graph
    listed = set(map(tuple, pairs))
    n = len(S)
    comp = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and (min(i, j), max(i, j)) not in listed:
                comp[i] |= 1 << j
    heavy = []
    def rec(Cl, wsum, minw, P):
        while P:
            low = P & -P
            v = low.bit_length() - 1
            P ^= low
            w2, m2 = wsum + weights[v], min(minw, weights[v])
            if w2 > U:
                if w2 - m2 <= U:
                    heavy.append(Cl + [v])
                continue
            rec(Cl + [v], w2, m2, P & comp[v])
    rec([], 0, 10 ** 18, (1 << n) - 1)
    nfail = 0
    for K in heavy:
        xsK = [xs[i] for i in K]
        E = [g for g in range(len(gens)) if all((gens[g][2] >> a) & 1 for a in xsK)]
        Emask = sum(1 << g for g in E)
        if any((Emask & ~o) == 0 for o in oks):
            continue
        if V.spans_at_most_plane([v for g in E for v in gens[g][1]]):
            continue
        st, info = eng.sdp(sum(1 << ex2en[g] for g in E))
        nsdp += 1
        rb = eng.robustify(info, sum(1 << ex2en[g] for g in E)) if st is False else None
        if rb is None:
            nfail += 1
            print('  heavy clique %s NOT certified (status %s)' % (K, st), flush=True)
            continue
        h = rationalize(rb[1])
        okx = V.ok_mask(V.hermitian(h), gens)
        if (Emask & ~okx) != 0 or h[0] + h[1] + h[2] >= 0:
            nfail += 1
            continue
        certs.append(h)
        oks.append(okx)
    print('minimal heavy cliques %d, uncertified %d' % (len(heavy), nfail))
    print('test words %d, total weight %d, pairs %d, certified incompatible %d (rank %d), certificates %d, sdps %d  %.0fs'
          % (len(S), sum(weights), len(S) * (len(S) - 1) // 2, len(pairs), nrank, len(certs), nsdp, time.time() - t0))
    json.dump({'description': 'E57 six-basis orbit [10,11,12,14,16,19]: weighted pair certificate (Part III of verify_e1.py). '
                              'Listed pairs of test words are not jointly excludable by one Bob POVM at G = I; every '
                              'clique of the other pairs has weight <= U, so every Bob setting excludes weight <= U.',
               'bases': BASES, 'basis_library_indices': core.IDX, 'test_set': S, 'weights': weights, 'U': U,
               'incompatible_pairs': pairs, 'certs': certs}, open(out, 'w'))


if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_P42.json')
    if len(sys.argv) > 3:
        wm = {int(a): int(b) for a, b in (t.split(':') for t in sys.argv[2].split(','))}
        main(out, wm, int(sys.argv[3]))
    else:
        main(out)
