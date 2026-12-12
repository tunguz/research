#!/usr/bin/env python3
"""Diagnose one word pair that indep_lb could not certify as infeasible.
Compares my generator set with the track's (povm_check.Cone + FastCone),
computes the dual SDP optimum (several normalisations), the primal distance
min ||I - sum gens||_F (Clarabel and SCS), and tries an explicit POVM.
Usage: diag_pair.py IDX(comma) W1 W2 [OUT.json]"""
import itertools
import json
import os
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2', 'e57', 'seven')
sys.path.insert(0, HERE)
sys.path.insert(0, TRACK)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))
sys.path.insert(0, os.path.join(ROOT, 'search'))
import indep_lb as IL


def main():
    import cvxpy as cp
    idx = [int(t) for t in sys.argv[1].split(',')]
    w1, w2 = int(sys.argv[2]), int(sys.argv[3])
    from common import alice_from, Config, PC
    import fastcone as FCn
    alice = alice_from('e57', idx)
    I = IL.Inst(alice)
    words = list(itertools.product(*[range(3) for _ in range(7)]))
    W1, W2 = words[w1], words[w2]
    out = {'idx': idx, 'w1': [w1, list(W1)], 'w2': [w2, list(W2)]}
    print('words', W1, W2)
    print('ray ids w1', [I.rid[x][W1[x]] for x in range(7)], 'w2', [I.rid[x][W2[x]] for x in range(7)])
    lm1, pm1 = I.word_gens(W1)
    lm2, pm2 = I.word_gens(W2)
    lm, pm = lm1 & lm2, pm1 & pm2
    Ls = [i for i in range(len(I.lines)) if (lm >> i) & 1]
    Ps = [i for i in range(len(I.dr)) if (pm >> i) & 1]
    print('mine: lines', len(Ls), 'planes', len(Ps), Ps)
    out['mine'] = {'n_lines': len(Ls), 'planes': Ps}
    # track generator set
    C = Config(alice)
    base = PC.Cone(C, None)
    fc = FCn.FastCone(base)
    E = (1 << len(base.masks)) - 1
    for g, m in enumerate(base.masks):
        if not ((m >> w1) & 1 and (m >> w2) & 1):
            E &= ~(1 << g)
    tL = [g for g in range(base.nl) if (E >> g) & 1]
    tP = [g - base.nl for g in range(base.nl, len(base.masks)) if (E >> g) & 1]
    print('track: lines', len(tL), 'planes', len(tP))
    t, st = fc.dist(E)
    print('track FastCone dist', t, st, 'feasible?', fc.feasible(E))
    out['track'] = {'n_lines': len(tL), 'n_planes': len(tP), 'fastcone_dist': t, 'status': st}
    # match track lines with mine
    unmatched_track = [g for g in tL if not any(abs(abs(np.vdot(base.lines[g], I.lines[i])) - 1) < 1e-8 for i in Ls)]
    unmatched_mine = [i for i in Ls if not any(abs(abs(np.vdot(base.lines[g], I.lines[i])) - 1) < 1e-8 for g in tL)]
    print('track lines not in mine', len(unmatched_track), 'mine not in track', len(unmatched_mine))
    out['unmatched_track_lines'] = len(unmatched_track)
    out['unmatched_mine_lines'] = len(unmatched_mine)
    for i in unmatched_mine:
        v = I.lines[i]
        ov = [abs(np.vdot(a, v)) for a in I.dr]
        print('  my extra line', i, 'min overlaps with rays', sorted(ov)[:4])
    # dual SDP with several normalisations
    res = {}
    for norm in ('box', 'trace', 'fro'):
        H = cp.Variable((3, 3), hermitian=True)
        cons = []
        for i in Ls:
            v = I.lines[i]
            cons.append(cp.real(cp.trace(H @ np.outer(v, v.conj()))) >= 0)
        for i in Ps:
            U = I.planes[i]
            cons.append(U.conj().T @ H @ U >> 0)
        if norm == 'box':
            cons += [H + np.eye(3) >> 0, np.eye(3) - H >> 0]
            obj = cp.Minimize(cp.real(cp.trace(H)))
        elif norm == 'trace':
            cons += [cp.real(cp.trace(H)) >= -1, np.eye(3) - H >> 0]
            obj = cp.Minimize(cp.real(cp.trace(H)))
        else:
            cons += [cp.norm(cp.hstack([cp.real(cp.vec(H)), cp.imag(cp.vec(H))]), 2) <= 1]
            obj = cp.Minimize(cp.real(cp.trace(H)))
        prob = cp.Problem(obj, cons)
        for solver in ('CLARABEL', 'SCS'):
            try:
                kw = {'eps': 1e-10, 'max_iters': 200000} if solver == 'SCS' else {}
                prob.solve(solver=solver, **kw)
                Hv = (H.value + H.value.conj().T) / 2
                viol = 0.0
                for i in Ls:
                    v = I.lines[i]
                    viol = max(viol, -float(np.real(v.conj() @ Hv @ v)))
                for i in Ps:
                    U = I.planes[i]
                    viol = max(viol, -float(np.linalg.eigvalsh(U.conj().T @ Hv @ U).min()))
                res[norm + '/' + solver] = {'opt': prob.value, 'status': prob.status, 'viol': viol,
                                            'tr_shifted': float(np.real(np.trace(Hv))) + 3 * max(viol, 0)}
            except Exception as e:
                res[norm + '/' + solver] = {'err': repr(e)}
            print('dual', norm, solver, res[norm + '/' + solver])
    out['dual'] = res
    # primal distance with my generators
    for solver in ('CLARABEL', 'SCS'):
        expr = 0
        cons = []
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(I.lines[i], I.lines[i].conj()) for q, i in enumerate(Ls))
        Xs = []
        for i in Ps:
            X = cp.Variable((2, 2), hermitian=True)
            Xs.append(X)
            expr = expr + I.planes[i] @ X @ I.planes[i].conj().T
            cons.append(X >> 0)
        D = expr - np.eye(3)
        prob = cp.Problem(cp.Minimize(cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2)), cons)
        kw = {'eps': 1e-11, 'max_iters': 500000} if solver == 'SCS' else {}
        try:
            prob.solve(solver=solver, **kw)
            out['primal_dist_' + solver] = [prob.value, prob.status]
            if Ls:
                cv = np.asarray(c.value).ravel()
                print('  line coefs: max', cv.max(), 'sum', cv.sum(), 'n>1e-6', int((cv > 1e-6).sum()))
            for X, i in zip(Xs, Ps):
                print('  plane', i, 'eig', np.linalg.eigvalsh((X.value + X.value.conj().T) / 2))
        except Exception as e:
            out['primal_dist_' + solver] = ['err', repr(e)]
        print('primal distance', solver, out['primal_dist_' + solver])
    if len(sys.argv) > 4:
        json.dump(out, open(sys.argv[4], 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
