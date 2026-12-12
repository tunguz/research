#!/usr/bin/env python3
"""Build cert_I.json: exact (integer, Z[sqrt(-3)]) certificates that every
inclusion-minimal closed 6-subset of the 72-word test set S72 (word orbits
2, 4, 6 of the 36-element symmetry group) is NOT excludable by one Bob POVM at
G = I.  Certificates come from the direct Clarabel SOCP of core.Engine (dual
ray), robustified (shift by tau/4 * I) and rounded to integers; each one is
then checked EXACTLY with verify_e1's arithmetic before being accepted.
Usage: make_cert_I.py [out.json]"""
import json
import math
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core            # noqa: E402
import verify_e1 as V  # noqa: E402

BASES = [[[0, 0, 0], [0, 2, 4], [0, 4, 2]],
         [[0, 0, 1], [0, 2, 5], [0, 4, 3]],
         [[0, 0, 2], [0, 2, 0], [0, 4, 4]],
         [[0, 0, 4], [0, 2, 2], [0, 4, 0]],
         [[0, 1, 0], [0, 3, 4], [0, 5, 2]],
         [[0, 1, 3], [0, 3, 1], [0, 5, 5]]]


def rationalize(H, N=2 ** 30):
    h = [int(round(N * H[0, 0].real)), int(round(N * H[1, 1].real)), int(round(N * H[2, 2].real))]
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        h.append(int(round(N * H[i, j].real)))
        h.append(int(round(N * H[i, j].imag / math.sqrt(3))))
    return h


def main(out, orbits=(2, 4, 6), k=6, words=None, weights=None, U=None):
    t0 = time.time()
    eng = core.Engine()
    # check that the exponent data reproduce the library rays (numerically)
    zeta = np.exp(1j * np.pi / 3)
    for x, B in enumerate(BASES):
        for o, r in enumerate(B):
            v = np.array([zeta ** k for k in r]) / np.sqrt(3)
            assert core.same_ray(v, eng.C.rays[3 * x + o]), 'exponent data mismatch'
    cfg = V.build(BASES)
    gens = cfg['gens']
    assert len(gens) == eng.ng, (len(gens), eng.ng)
    # map exact generator index -> engine generator index (by word mask)
    emap = {m: i for i, m in enumerate(eng.masks)}
    ex2en = [emap[g[2]] for g in gens]
    assert sorted(ex2en) == list(range(eng.ng))
    S_words = sorted(words) if words is not None else sorted(w for o in orbits for w in eng.orbits[o])
    S = [list(eng.C.words[w]) for w in S_words]
    widx = cfg['widx']
    sidx = [widx[tuple(w)] for w in S]

    def restrict(msk):
        r = 0
        for b, wi in enumerate(sidx):
            if (msk >> wi) & 1:
                r |= 1 << b
        return r
    rmask = [restrict(g[2]) for g in gens]
    wts = [1] * len(S) if weights is None else [int(weights[w]) for w in S_words]
    Uthr = (k - 1) if U is None else U
    def wsum(T):
        return sum(wts[b] for b in core.bits(T))
    distinct = sorted(set(rmask))
    FULL = (1 << len(S)) - 1
    seen = {FULL}
    frontier = [FULL]
    minimal = []
    while frontier:
        nxt = []
        for T in frontier:
            is_min = True
            for m in distinct:
                T2 = T & m
                if T2 == T:
                    continue
                if wsum(T2) > Uthr:
                    is_min = False
                    if T2 not in seen:
                        seen.add(T2)
                        nxt.append(T2)
            if is_min and wsum(T) > Uthr:
                minimal.append(T)
        frontier = nxt
    print('closed sets >= 6: %d, minimal %d (%.0fs)' % (len(seen), len(minimal), time.time() - t0), flush=True)
    certs = []        # integer data
    oks = []          # exact OK masks (exact generator indexing)
    nrank = nsdp = nfail = 0
    last = 0
    for n, T in enumerate(minimal):
        E = [g for g in range(len(gens)) if (T & ~rmask[g]) == 0]
        vecs = [v for g in E for v in gens[g][1]]
        if V.spans_at_most_plane(vecs):
            nrank += 1
            continue
        Emask = sum(1 << g for g in E)
        hit = None
        order = list(range(last, len(oks))) + list(range(0, last))
        for i in order:
            if (Emask & ~oks[i]) == 0:
                hit = i
                break
        if hit is not None:
            last = hit
            continue
        Een = sum(1 << ex2en[g] for g in E)
        st, info = eng.sdp(Een)
        nsdp += 1
        if st is not False:
            nfail += 1
            print('  target %d: SDP status %s (not infeasible!)' % (n, st), flush=True)
            continue
        rb = eng.robustify(info, Een)
        if rb is None:
            nfail += 1
            print('  target %d: certificate could not be robustified' % n, flush=True)
            continue
        okf, Hs = rb
        h = rationalize(Hs)
        H = V.hermitian(h)
        assert h[0] + h[1] + h[2] < 0
        okx = V.ok_mask(H, gens)
        if (Emask & ~okx) != 0:
            nfail += 1
            print('  target %d: rounded certificate fails exactly' % n, flush=True)
            continue
        certs.append(h)
        oks.append(okx)
        last = len(oks) - 1
        if len(certs) % 200 == 0:
            print('  %d/%d targets, certs %d, rank %d, sdps %d, fails %d  %.0fs'
                  % (n, len(minimal), len(certs), nrank, nsdp, nfail, time.time() - t0), flush=True)
    print('done: targets %d rank-deficient %d certs %d sdps %d fails %d  %.0fs'
          % (len(minimal), nrank, len(certs), nsdp, nfail, time.time() - t0), flush=True)
    json.dump({'description': 'E57 six-basis orbit [10,11,12,14,16,19]: exact certificates that no Bob POVM at G = I '
                              'excludes %d or more words of the test set (Part I of verify_e1.py)' % k,
               'bases': BASES, 'basis_library_indices': core.IDX,
               'test_set': S, 'k': k, 'weights': wts, 'U': Uthr, 'certs': certs,
               'stats': {'closed_sets_ge_k': len(seen), 'minimal': len(minimal), 'rank_deficient': nrank,
                         'sdps': nsdp, 'fails': nfail}}, open(out, 'w'))


if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_I.json')
    orbits = tuple(int(t) for t in sys.argv[2].split(',')) if len(sys.argv) > 2 else (2, 4, 6)
    k = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    main(out, orbits, k)
