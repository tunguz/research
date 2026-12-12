#!/usr/bin/env python3
"""Independent full pass over all 6533 closed-set representatives: distance
between C(T) cap {Tr = 1} and W_A cap {Tr = 1} with ONE compiled cvxpy
problem (DPP): all 111 generators (rebuilt from scratch) are present, each
switched on/off by a 0/1 parameter z_g (c_l <= z_l, X_p <= z_p I; exact,
since every term has trace <= Tr G = 1).
Usage: dpp_all.py out.jsonl part nparts"""
import json
import os
import sys
import time

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_wtest import build, LAND  # noqa: E402


def main():
    out = sys.argv[1]
    part, nparts = int(sys.argv[2]), int(sys.argv[3])
    S, rays, words, slot, sidx, gens, perp_basis = build()
    NWb = len(words)
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    Ls = [g for g in gens if g[0] == 'L']
    Ps = [g for g in gens if g[0] == 'P']
    zL = cp.Parameter(len(Ls), nonneg=True)
    zP = cp.Parameter(len(Ps), nonneg=True)
    c = cp.Variable(len(Ls), nonneg=True)
    cons = [c <= zL]
    expr = sum(c[q] * np.outer(g[1], g[1].conj()) for q, g in enumerate(Ls))
    for q, g in enumerate(Ps):
        X = cp.Variable((2, 2), hermitian=True)
        cons += [X >> 0, zP[q] * np.eye(2) - X >> 0]
        U = perp_basis(g[1])
        expr = expr + U @ X @ U.conj().T
    G = cp.Variable((3, 3), hermitian=True)
    H = cp.Variable((3, 3), hermitian=True)
    cons += [G == expr, cp.real(cp.trace(G)) == 1, cp.real(cp.trace(H)) == 1]
    for w in A:
        acc = 0
        for x, o in enumerate(words[w]):
            Y = cp.Variable((2, 2), hermitian=True)
            cons.append(Y >> 0)
            U = perp_basis(rays[sidx[(x, o)]])
            acc = acc + U @ Y @ U.conj().T
        cons.append(H == acc)
    prob = cp.Problem(cp.Minimize(cp.norm(G - H, 'fro')), cons)
    assert prob.is_dpp()
    Lmask = np.array([g[2] for g in Ls])     # nL x NW
    Pmask = np.array([g[2] for g in Ps])
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(json.loads(l)['i'])
    f = open(out, 'a')
    t0 = time.time()
    order = np.argsort(-sizes, kind='stable')
    for cnt, i in enumerate(order):
        i = int(i)
        if cnt % nparts != part or i in done:
            continue
        T = np.unpackbits(packed[i])[:NWb].astype(bool)
        el = np.all(Lmask[:, T], axis=1)
        ep = np.all(Pmask[:, T], axis=1)
        rec = {'i': i, 'size': int(sizes[i]), 'nL': int(el.sum()), 'nP': int(ep.sum())}
        vecs = [Ls[q][1] for q in np.nonzero(el)[0]] + [u for q in np.nonzero(ep)[0] for u in perp_basis(Ps[q][1]).T]
        rec['vec_rank'] = int(np.linalg.matrix_rank(np.array(vecs), tol=1e-8)) if vecs else 0
        if rec['vec_rank'] == 0:
            rec['dW'] = None
        else:
            zL.value = el.astype(float)
            zP.value = ep.astype(float)
            try:
                prob.solve(solver='CLARABEL')
                rec['dW'] = float(prob.value) if prob.value is not None else None
                rec['st'] = prob.status
            except Exception as e:
                rec['dW'] = None
                rec['st'] = 'error %s' % e
        f.write(json.dumps(rec) + '\n')
        f.flush()
        if cnt % 100 == part:
            print(cnt, rec, '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
