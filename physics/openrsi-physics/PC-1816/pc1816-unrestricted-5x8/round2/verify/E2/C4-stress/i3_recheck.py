#!/usr/bin/env python3
"""Verifier C4-stress: re-check of I/3 membership for orbits where the primal
oracle reported a worst distance ~1e-8 at I/3 (noise vs genuine).  For every
word with primal distance > 1e-9 at I/3: re-solve with SCS (high accuracy) and
with E2-style dual (box-normalised, Clarabel, tol 1e-12), plus the distance at
G = I/3 for the word's ray set using the DUAL with trace normalisation.
Numerical.  Usage: i3_recheck.py OUT.json idx1 idx2 ..."""
import json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy import sparse
import clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L


def dual_box(rays, rs, G, tol=1e-12):
    """min tr(H G) s.t. U_r^dag H U_r >= 0, |h_j| <= 1 (own implementation)."""
    Us = [L.plane_U(rays[r]) for r in rs]
    E = [L.from_coords(np.eye(9)[j]) for j in range(9)]
    rows = []
    for U in Us:
        Lr = np.zeros((4, 9))
        for j in range(9):
            C = U.conj().T @ E[j] @ U
            p, q, z = C[0, 0].real, C[1, 1].real, C[0, 1]
            Lr[:, j] = [p + q, p - q, 2 * z.real, 2 * z.imag]
        rows.append(-Lr)
    A = sparse.csc_matrix(np.vstack([np.eye(9), -np.eye(9)] + rows))
    b = np.concatenate([np.ones(18), np.zeros(4 * len(Us))])
    c = np.array([np.real(np.trace(E[j] @ G)) for j in range(9)])
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(sparse.csc_matrix((9, 9)), c, A, b,
                                 [clarabel.NonnegativeConeT(18)] + [clarabel.SecondOrderConeT(4)] * len(Us), st).solve()
    return float(sol.obj_val), str(sol.status)


def main():
    out = sys.argv[1]
    idxs = [tuple(int(t) for t in a.split(',')) for a in sys.argv[2:]]
    rays, bases = L.load_library()
    orc_c = L.Oracle(rays, 'clarabel')
    orc_s = L.Oracle(rays, 'scs')
    G = np.eye(3) / 3
    g = L.coords(G)
    res = {}
    for idx in idxs:
        B7 = [bases[b] for b in idx]
        leaves, nc = L.max_violation(orc_c, B7, g)
        recs = []
        for ub, s, st, w in leaves[:40]:
            rs = sorted(set(B7[x][o] for x, o in enumerate(w)))
            ub_s, s_s, st_s = orc_s.dist(rs, g)
            vd, std = dual_box(rays, rs, 3 * G)
            recs.append({'word': list(w), 'n_rays': len(rs), 'primal_clarabel_ub': ub, 'primal_clarabel_obj': s,
                         'primal_clarabel_status': st, 'primal_scs_ub': ub_s, 'primal_scs_obj': s_s,
                         'primal_scs_status': st_s, 'dual_box_value_at_I': vd, 'dual_status': std})
        res[str(list(idx))] = {'n_leaves_gt_1e-9': len(leaves), 'words': recs}
        print(idx, len(leaves), [(r['word'], '%.1e' % r['primal_clarabel_ub'], '%.1e' % r['primal_scs_ub'],
                                  '%.1e' % r['dual_box_value_at_I']) for r in recs[:6]], flush=True)
    json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
