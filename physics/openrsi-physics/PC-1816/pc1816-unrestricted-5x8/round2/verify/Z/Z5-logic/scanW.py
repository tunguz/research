#!/usr/bin/env python3
"""Z5 audit: are the certified sample points of track Z really in W?

For each distinct certified point G (trace 1) of the given pointsG files and
each Alice word w, compute the Frobenius distance from G to the single-word
cone C(w) = sum_{a in w} PSD(a^perp) (own direct-Clarabel SOCP; rays rebuilt
from the certificate's exact seed columns, steered convention as in
verify_certs.py).  A word at distance > TOL means G is (numerically) not in W.
Writes scanW_<file>.json (checkpointed per point) in this folder.
Usage: scanW.py TOL pointsG_file [...]
"""
import itertools
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check_points as IC  # noqa: E402  (own exact helpers)


def herm_vec(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


EB = [np.array([[1, 0], [0, 0]], dtype=complex), np.array([[0, 0], [0, 1]], dtype=complex),
      np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, 1j], [-1j, 0]], dtype=complex)]


def perp_U(a):
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    U = np.array([vh[1].conj(), vh[2].conj()]).T
    assert np.allclose(a.conj() @ U, 0, atol=1e-12)
    return U


def dist_to_word_cone(G, Us):
    nP = len(Us)
    n = 4 * nP + 9 + 1
    cols = [np.array([herm_vec(U @ B @ U.conj().T) for B in EB]).T for U in Us]
    Aeq = np.hstack(cols + [np.eye(9), np.zeros((9, 1))])
    blocks = [sp.csc_matrix(Aeq)]
    b = [herm_vec(G)]
    cones = [clarabel.ZeroConeT(9)]
    T = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], dtype=float)
    for p in range(nP):
        row = sp.lil_matrix((4, n))
        row[:, 4 * p: 4 * p + 4] = -T
        blocks.append(row.tocsc())
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    W = np.diag([1, 1, 1] + [np.sqrt(2)] * 6)
    row = sp.lil_matrix((10, n))
    row[0, n - 1] = -1
    row[1:, 4 * nP: 4 * nP + 9] = -W
    blocks.append(row.tocsc())
    b.append(np.zeros(10))
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.vstack(blocks).tocsc()
    q = np.zeros(n)
    q[-1] = 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10
    st.tol_gap_rel = 1e-10
    st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, A, np.concatenate(b), cones, st).solve()
    return float(sol.x[-1]), str(sol.status)


def main():
    tol = float(sys.argv[1])
    for f in sys.argv[2:]:
        cert = json.load(open(f))
        bases = IC.build(cert)
        m = len(bases)
        fl = [[np.array([IC.cpx(t) for t in v]) for v in B] for B in bases]
        Uc = {(x, o): perp_U(fl[x][o]) for x in range(m) for o in range(3)}
        words = list(itertools.product(range(3), repeat=m))
        seen = {}
        out = {'file': os.path.basename(f), 'name': cert['name'], 'tol': tol, 'points': []}
        outp = os.path.join(HERE, 'scanW_%s' % os.path.basename(f))
        t0 = time.time()
        for P in cert['points']:
            if P.get('lower_bound_settings') is None:
                continue
            key = json.dumps(P['G'])
            if key in seen:
                out['points'].append({'label': P['label'], 'duplicate_of': seen[key]})
                continue
            seen[key] = P['label']
            G = np.array([[IC.cpx(IC.E(*z)) for z in row] for row in P['G']])
            bad = []
            dmax = 0.0
            for wi, w in enumerate(words):
                d, s = dist_to_word_cone(G, [Uc[(x, o)] for x, o in enumerate(w)])
                dmax = max(dmax, d)
                if d > tol:
                    bad.append([list(w), d, s])
            bad.sort(key=lambda r: -r[1])
            out['points'].append({'label': P['label'], 'n_words_far': len(bad), 'max_dist': dmax,
                                  'far_words': bad[:20], 'eig': np.linalg.eigvalsh(G).tolist()})
            print(out['name'], P['label'], 'far words', len(bad), 'max dist %.2e' % dmax, '%.0fs' % (time.time() - t0),
                  flush=True)
            json.dump(out, open(outp, 'w'), indent=1)
        json.dump(out, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
