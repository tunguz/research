#!/usr/bin/env python3
"""Retry the pairs that pairdist.py could not certify, with Clarabel default
tolerances and with a cvxpy (Clarabel) re-formulation; exact-check any Z found.
Writes retry_failed.json and the corrected per-point bounds."""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairdist as PD  # noqa: E402


def solve_default(G3, lines_c, planes_U):
    import clarabel
    import scipy.sparse as sp
    q = np.array([np.real(np.trace(E @ G3)) for E in PD.HB])
    rows, b, cones = [], [], []
    if lines_c:
        L = np.array([[np.real(np.conj(p) @ E @ p) for E in PD.HB] for p in lines_c])
        rows.append(-L)
        b.append(np.zeros(len(lines_c)))
        cones.append(clarabel.NonnegativeConeT(len(lines_c)))
    for U in planes_U:
        M = np.array([U.conj().T @ E @ U for E in PD.HB])
        R = np.array([M[:, 0, 0].real + M[:, 1, 1].real, M[:, 0, 0].real - M[:, 1, 1].real,
                      2 * M[:, 0, 1].real, 2 * M[:, 0, 1].imag])
        rows.append(-R)
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    R = np.vstack([np.zeros((1, 9)), -np.diag(PD.FW)])
    rows.append(R)
    bb = np.zeros(10)
    bb[0] = 1.0
    b.append(bb)
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.csc_matrix(np.vstack(rows))
    st = clarabel.DefaultSettings()
    st.verbose = False
    solver = clarabel.DefaultSolver(sp.csc_matrix((9, 9)), q, A, np.concatenate(b), cones, st)
    sol = solver.solve()
    return float(sol.obj_val), np.array(sol.x), str(sol.status)


def main():
    specs = PD.load_specs()
    allrecs = {}
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(PD.FAM, fn)):
            x = json.loads(l)
            allrecs[(x['name'], x['point'], fn)] = x
    out = []
    corrected = []
    for l in open(os.path.join(HERE, 'pairdist_all.jsonl')):
        x = json.loads(l)
        if not x['failed_exact']:
            continue
        rec = allrecs[(x['name'], x['point'], x['file'])]
        bases = PD.exact_rays(specs[x['name']])
        words = list(itertools.product(*[range(3) for _ in bases]))
        Gf = np.array([[complex(*z) for z in row] for row in rec['G']])
        Gh = (Gf + Gf.conj().T) / 2
        G3 = 3 * Gh / np.trace(Gh).real
        from controls import exact_G
        Gq = exact_G(rec['G'])
        still = []
        for (i, j) in [tuple(p[:2]) for p in x['failed_exact']]:
            lines_q, shared_q = PD.pair_structure(words[i], words[j], bases)
            lines_c = [np.array([PD.to_complex(e) for e in p]) for p in lines_q]
            lines_c = [c / np.linalg.norm(c) for c in lines_c]
            planes_U = []
            for a in shared_q:
                c = np.array([PD.to_complex(e) for e in a])
                c = c / np.linalg.norm(c)
                _, _, vh = np.linalg.svd(c.conj()[None, :])
                planes_U.append(np.array([vh[1].conj(), vh[2].conj()]).T)
            val, z, st = solve_default(G3, lines_c, planes_U)
            d = -val
            ok = False
            if d > 1e-7 and (st.startswith('Solved') or st.startswith('AlmostSolved')):
                ok, _ = PD.exact_check(z, d / 6.0, lines_q, shared_q, Gq)
            out.append({'name': x['name'], 'point': x['point'], 'file': x['file'], 'pair': [i, j], 'dist_default_tol': d,
                        'status': st, 'exact_certified_on_retry': bool(ok)})
            print(out[-1], flush=True)
            if not ok:
                still.append([i, j])

        def min_vc(edges):
            verts = sorted({v for e in edges for v in e})
            if not edges:
                return 0
            for k in range(len(verts) + 1):
                for C in itertools.combinations(verts, k):
                    if all(e[0] in C or e[1] in C for e in edges):
                        return k
        corrected.append({'name': x['name'], 'point': x['point'], 'file': x['file'], 'size': x['size'],
                          'uncertified_pairs_after_retry': still, 'exact_bound_after_retry': x['size'] - min_vc(still)})
    json.dump({'retries': out, 'corrected_bounds': corrected}, open(os.path.join(HERE, 'retry_failed.json'), 'w'), indent=1)
    for c in corrected:
        print(c, flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    main()
