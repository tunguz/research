"""Controls for the independent oracle:
 1. regenerate the exact certificates for the clique pairs and the P435 pairs,
    save them (certs_bc.json), and re-check a random sample of them with a
    second exact implementation (sympy, sqrt(-3) symbolic, exponent-defined
    vectors) including the OK/not-OK status of all 126 generators;
 2. positive controls: four Alice rays from four different bases forming a
    weighted tight frame give one POVM excluding 144 words; the oracle (with
    all certificates of step 1 cached) must call these 144-word sets and random
    pairs / 6-subsets of them FEASIBLE, never 'infeasible-exact'."""
import os
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import itertools
import json
import random
import time
from collections import Counter

import numpy as np
import sympy as sp
from scipy.optimize import linprog

import geom
import oracle

TRACK = '../../../e57/unresolved/'


def main():
    t0 = time.time()
    G = geom.Geo()
    O = oracle.Oracle(G)
    cl = json.load(open(TRACK + 'clique.json'))['clique']
    for w1, w2 in itertools.combinations(cl, 2):
        O.decide(G.elig((1 << w1) | (1 << w2)))
    d = json.load(open(TRACK + 'cert_P435.json'))
    S = [G.widx[tuple(w)] for w in d['test_set']]
    for i, j in d['incompatible_pairs']:
        O.decide(G.elig((1 << S[i]) | (1 << S[j])))
    print('certificates generated: %d  %.0fs' % (len(O.certs), time.time() - t0), flush=True)
    json.dump([{'ok': hex(ok), 'H': Hx, 'den': oracle.DEN} for ok, Hx in O.certs], open('certs_bc.json', 'w'))

    # ---- sympy re-check of a sample ----
    s3 = sp.sqrt(3)
    zeta = sp.Rational(1, 2) + sp.I * s3 / 2

    def svec(v):          # Eisenstein pairs -> sympy
        return sp.Matrix([a + b * zeta for a, b in v])

    slines = [svec(v) for v in G.lines]
    splanes = [[svec(u) for u in P] for P in G.plane_basis]
    random.seed(1)
    sample = random.sample(range(len(O.certs)), min(25, len(O.certs)))
    mism = 0
    for ci in sample:
        ok, Hx = O.certs[ci]
        H = sp.zeros(3, 3)
        for i in range(3):
            for j in range(3):
                x, q = Hx[i][j]
                H[i, j] = (sp.Integer(x) + sp.Integer(q) * sp.I * s3) / oracle.DEN
        assert sp.simplify(H - H.H) == sp.zeros(3, 3)
        tr = sp.nsimplify(sp.expand(H.trace()))
        assert tr < 0
        for g in range(G.ng):
            if g < G.nl:
                v = slines[g]
                val = sp.expand((v.H * H * v)[0, 0])
                val = sp.nsimplify(sp.re(val)) if sp.im(val) == 0 else None
                good = val is not None and val >= 0
            else:
                u1, u2 = splanes[g - G.nl]
                m11 = sp.expand((u1.H * H * u1)[0, 0])
                m22 = sp.expand((u2.H * H * u2)[0, 0])
                m12 = sp.expand((u1.H * H * u2)[0, 0])
                det = sp.expand(m11 * m22 - m12 * sp.conjugate(m12))
                good = bool(sp.re(m11) >= 0 and sp.re(m22) >= 0 and sp.re(det) >= 0)
            if good != bool((ok >> g) & 1):
                mism += 1
    print('sympy re-check of %d sampled certificates over all 126 generators: mismatches %d  %.0fs'
          % (len(sample), mism, time.time() - t0), flush=True)

    # ---- positive controls ----
    quads = []
    for xs in itertools.combinations(range(6), 4):
        for os_ in itertools.product(range(3), repeat=4):
            vs = [G.fvecs_ray(3 * x + o) if hasattr(G, 'fvecs_ray') else G._fvec(G.rays[3 * x + o])
                  for x, o in zip(xs, os_)]
            A = np.array([oracle.hrow(v) for v in vs]).T      # columns: v v^dag as h-functional
            # I = sum lam_i v_i v_i^dag  <=>  A lam = c (h-functional of Tr)
            c = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0.])
            r = linprog(np.zeros(4), A_eq=A, b_eq=c, bounds=[(0, None)] * 4, method='highs')
            if r.status == 0:
                quads.append((xs, os_))
    print('weighted tight frames from 4 Alice rays of 4 bases: %d' % len(quads), flush=True)
    res = Counter()
    nsub = Counter()
    random.seed(2)
    for xs, os_ in quads:
        T = 0
        for i, w in enumerate(G.words):
            if all(w[x] != o for x, o in zip(xs, os_)):
                T |= 1 << i
        assert T.bit_count() == 144
        st, dd = O.decide(G.elig(T))
        res[st] += 1
        ws = [i for i in range(G.nw) if (T >> i) & 1]
        for k in (2, 6):
            for _ in range(3):
                sub = random.sample(ws, k)
                st2, _ = O.decide(G.elig(sum(1 << u for u in sub)))
                nsub[(k, st2)] += 1
    print('positive controls: 144-word sets %s; random subsets %s  %.0fs'
          % (dict(res), dict(nsub), time.time() - t0), flush=True)
    json.dump({'n_certs_bc': len(O.certs), 'sympy_sample': len(sample), 'sympy_mismatches': mism,
               'n_tight_frame_quads': len(quads), 'T144_outcomes': dict(res),
               'random_subset_outcomes': {'%d:%s' % k: v for k, v in nsub.items()},
               'oracle_stats': O.stats, 'seconds': time.time() - t0},
              open('res_control.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
