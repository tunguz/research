#!/usr/bin/env python3
"""Verifier C4-stress: probes for the near-I/3 structure of W.
(1) tolerance scaling: relaxation-free W extents (all minimal ray sets) with
    Clarabel feasibility/gap tolerance tol in {1e-6 ... 1e-12}.  A genuine
    extent is tol-independent; a tangential-contact artefact shrinks ~ sqrt(tol)
    (first-order rigid: ~ tol).
(2) first-order (tangent-cone) test: max tr(D X) s.t. tr X = 0, |X_j| <= 1 (box on
    the 9 real coordinates), X + lam_w I in K_w for every minimal ray set w
    (lam_w free).  This cone T contains the tangent cone of W at I/3, so
    T = {0} implies W = {I/3}.  Scale-free (values 0 or O(1)).  Numerical.
Usage: ambig_probe.py OUT.json idx1 idx2 ...   (idx as comma lists)"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy import sparse
import clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L


def build(orc, raysets, D, mode, tol):
    nG = 9
    nlam = len(raysets) if mode == 'tangent' else 0
    nv = nG + nlam + sum(4 * len(s) for s in raysets)
    er, ec, ev = [], [], []
    sr, sc, sv = [], [], []
    row = 0; off = nG + nlam; srow = 0
    Icoord = L.coords(np.eye(3))
    for wi, s in enumerate(raysets):
        for j in range(9):
            er.append(row + j); ec.append(j); ev.append(-1.0)
            if mode == 'tangent' and Icoord[j] != 0:
                er.append(row + j); ec.append(nG + wi); ev.append(-Icoord[j])
        for r in sorted(s):
            M = orc.M[r]
            for j in range(9):
                for t in range(4):
                    if abs(M[j, t]) > 1e-15:
                        er.append(row + j); ec.append(off + t); ev.append(M[j, t])
            for a in range(4):
                for t in range(4):
                    if L.SOC_Q[a, t] != 0:
                        sr.append(srow + a); sc.append(off + t); sv.append(L.SOC_Q[a, t])
            srow += 4; off += 4
        row += 9
    for j in range(3):
        er.append(row); ec.append(j); ev.append(1.0)
    neq = row + 1
    Aeq = sparse.csc_matrix((ev, (er, ec)), shape=(neq, nv))
    Asoc = sparse.csc_matrix((sv, (sr, sc)), shape=(srow, nv))
    blocks = [Aeq]
    b = [np.zeros(neq)]
    cones = [clarabel.ZeroConeT(neq)]
    if mode == 'tangent':
        Abox = sparse.hstack([sparse.vstack([sparse.eye(9), -sparse.eye(9)]), sparse.csc_matrix((18, nv - 9))])
        blocks.append(Abox); b.append(np.ones(18)); cones.append(clarabel.NonnegativeConeT(18))
    else:
        b[0][neq - 1] = 1.0
    blocks.append(Asoc); b.append(np.zeros(srow)); cones += [clarabel.SecondOrderConeT(4)] * (srow // 4)
    A = sparse.vstack(blocks).tocsc(); bb = np.concatenate(b)
    c = np.zeros(nv); c[:9] = -L.coords_dual(D)
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    st.max_iter = 500
    sol = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), c, A, bb, cones, st).solve()
    x = np.array(sol.x)
    return -float(sol.obj_val), L.from_coords(x[:9]), str(sol.status)


def main():
    out = sys.argv[1]
    idxs = [tuple(int(t) for t in a.split(',')) for a in sys.argv[2:]]
    rays, bases = L.load_library()
    orc = L.Oracle(rays)
    Ds = L.gellmann()
    res = {}
    for idx in idxs:
        t0 = time.time()
        B7 = [bases[b] for b in idx]
        ms = L.minimal_raysets(B7)
        rec = {'tol_scaling': {}, 'tangent': []}
        for tol in (1e-6, 1e-7, 1e-8, 1e-9, 1e-10, 1e-11, 1e-12):
            vals = []
            for k, D0 in enumerate(Ds):
                for sg in (1, -1):
                    v, G, st = build(orc, ms, sg * D0, 'full', tol)
                    vals.append((v, st))
            rec['tol_scaling']['%.0e' % tol] = {'max_ext': max(v for v, s in vals),
                                                'exts': [v for v, s in vals],
                                                'statuses': sorted(set(s for v, s in vals))}
        for k, D0 in enumerate(Ds):
            for sg in (1, -1):
                v, X, st = build(orc, ms, sg * D0, 'tangent', 1e-9)
                rec['tangent'].append({'k': k, 'sign': sg, 'val': v, 'status': st})
        rec['tangent_max'] = max(d['val'] for d in rec['tangent'])
        rec['time'] = time.time() - t0
        res[str(list(idx))] = rec
        print(idx, 'tol->max_ext', {t: '%.2e' % r['max_ext'] for t, r in rec['tol_scaling'].items()},
              'tangent_max %.3e' % rec['tangent_max'], '%.0fs' % rec['time'], flush=True)
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
