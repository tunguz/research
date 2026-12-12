#!/usr/bin/env python3
"""Independent check of the integer covers reported by cg_point.py (int_cols):
from the kit only the generator VECTORS are taken (lines, plane rays); the
words hit by each generator, the closure of each column, the union cover, and
the cone membership G in cone(column generators) (primal, cvxpy + SCS and
Clarabel, own formulation) are recomputed here.  Also a negative control for
the pair test: random pairs of words inside one feasible column must NOT be
certified incompatible.  Usage: verify_cover.py result.jsonl label [n_ctrl]"""
import json
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep import Indep, dual_sep, load_kit_alice, G_from_json, plane_basis  # noqa: E402

L = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def primal(G, lines, planes, solver):
    import cvxpy as cp
    c = cp.Variable(len(lines), nonneg=True) if lines else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    expr = 0
    if lines:
        expr = expr + sum(c[i] * np.outer(v, v.conj()) for i, v in enumerate(lines))
    Us = [plane_basis(a) for a in planes]
    for X, U in zip(Xs, Us):
        expr = expr + U @ X @ U.conj().T
    t = cp.Variable()
    cons = [cp.norm(cp.hstack([cp.real(cp.vec(G - expr, order='F')), cp.imag(cp.vec(G - expr, order='F'))]), 2) <= t] + [X >> 0 for X in Xs]
    prob = cp.Problem(cp.Minimize(t), cons)
    if solver == 'SCS':
        prob.solve(solver=cp.SCS, eps=1e-10, max_iters=200000)
    else:
        prob.solve(solver=cp.CLARABEL)
    # repair: clip to the cone and recompute the residual exactly
    M = np.zeros((3, 3), complex)
    if lines:
        cv = np.maximum(np.asarray(c.value).ravel(), 0)
        for ci, v in zip(cv, lines):
            M += ci * np.outer(v, v.conj())
    for X, U in zip(Xs, Us):
        Xv = (X.value + X.value.conj().T) / 2
        w, V = np.linalg.eigh(Xv)
        Xp = (V * np.maximum(w, 0)) @ V.conj().T
        M += U @ Xp @ U.conj().T
    return prob.status, float(np.linalg.norm(G - M))


def main():
    fn, lab = sys.argv[1], sys.argv[2]
    nctrl = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    sys.path.insert(0, L)
    import fl_common as FL
    S = FL.Setup()
    C = S.C
    I = Indep(C.alice)
    rec = [json.loads(l) for l in open(fn) if json.loads(l)['label'] == lab][-1]
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = G / np.trace(G).real
    allw = [I.word_rays(i) for i in range(len(I.words))]
    # my own hit test for each generator vector
    def hits(g):
        if g < S.nl:
            v = S.lines[g] / np.linalg.norm(S.lines[g])
            return np.array([any(abs(np.vdot(a, v)) < 1e-9 for a in R) for R in allw])
        a0 = S.plane_rays[g - S.nl]
        a0 = a0 / np.linalg.norm(a0)
        return np.array([any(abs(abs(np.vdot(a, a0)) - 1) < 1e-9 for a in R) for R in allw])
    cover = np.zeros(len(allw), bool)
    out = {'label': lab, 'eig': np.linalg.eigvalsh(G).tolist(), 'columns': []}
    rng = np.random.default_rng(7)
    ctrl_bad = 0
    ctrl_n = 0
    for col in rec['int_cols']:
        H = np.ones(len(allw), bool)
        for g in col:
            H &= hits(g)
        cover |= H
        lines = [S.lines[g] / np.linalg.norm(S.lines[g]) for g in col if g < S.nl]
        planes = [S.plane_rays[g - S.nl] / np.linalg.norm(S.plane_rays[g - S.nl]) for g in col if g >= S.nl]
        st1, r1 = primal(G, lines, planes, 'SCS')
        st2, r2 = primal(G, lines, planes, 'CLARABEL')
        # negative control: pairs inside this feasible column must not be separated
        idx = np.nonzero(H)[0]
        bad = 0
        k = min(nctrl, len(idx) * (len(idx) - 1) // 2)
        for _ in range(k):
            a, b = rng.choice(idx, 2, replace=False)
            Ls, Ps = I.pair_gens(int(a), int(b))
            Lr, Pb = I.gens_rows(Ls, Ps)
            stt, val, cert, delta, z = dual_sep(Lr, Pb, G)
            if cert < -1e-9:
                bad += 1
        ctrl_bad += bad
        ctrl_n += k
        out['columns'].append({'n_gens': len(col), 'n_lines': len(lines), 'n_planes': len(planes), 'size': int(H.sum()),
                               'scs': [st1, r1], 'clarabel': [st2, r2], 'ctrl_pairs': k, 'ctrl_separated': bad})
        print(len(col), 'size', int(H.sum()), 'SCS', st1, '%.2e' % r1, 'CLA', st2, '%.2e' % r2, 'ctrl', k, bad, flush=True)
    out['n_columns'] = len(rec['int_cols'])
    out['covers_all_words'] = bool(cover.all())
    out['n_uncovered'] = int((~cover).sum())
    out['max_residual_scs'] = max(c['scs'][1] for c in out['columns'])
    out['max_residual_clarabel'] = max(c['clarabel'][1] for c in out['columns'])
    out['ctrl_pairs_total'] = ctrl_n
    out['ctrl_separated_total'] = ctrl_bad
    print({k: v for k, v in out.items() if k != 'columns'}, flush=True)
    json.dump(out, open(os.path.join(HERE, 'cover_verify_%s.json' % lab), 'w'), indent=1)


if __name__ == '__main__':
    main()
