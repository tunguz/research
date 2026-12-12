#!/usr/bin/env python3
"""Verifier C4: support of the FULL W (all 3^7 words at once, no cutting planes) in given
directions, plus a floating-point-rigorous dual UPPER bound built from the solver duals:
   lambda I - D = sum_w H_w + S,  H_w in K_w^* (P_a H_w P_a >= 0 on a^perp for a in w), S >= 0
   =>  tr(D G) <= lambda for every G in W (tr G = 1).
The solver's y_w are repaired: H_w' = H_w + eps_w I with eps_w = max(0, -min_a mineig(B_a^dag H_w B_a)),
then lambda' = lambda_max(D + sum_w H_w').  The bound holds whatever the solver status
(only floating-point rounding ~1e-13 is not controlled).
Usage: full_bound.py JOBS.json OUT.jsonl TOL MODE   (MODE = all16 | track_argmax)"""
import itertools
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy import sparse
import clarabel

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib

TRACK_W = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/wset7.jsonl'


def build(cfg, blocks):
    nr = sum(len(bk) for bk in blocks)
    n = 9 + 4 * nr
    rows, cols, vals = [], [], []
    row = 0
    off = 9
    beq = []
    for bk in blocks:
        for i in range(9):
            rows.append(row + i); cols.append(i); vals.append(-1.0)
        for ray in bk:
            Mr = cfg.M[ray]
            nz = np.nonzero(Mr)
            for i, j in zip(*nz):
                rows.append(row + i); cols.append(off + j); vals.append(Mr[i, j])
            off += 4
        row += 9
        beq += [0.0] * 9
    for i in range(3):
        rows.append(row); cols.append(i); vals.append(1.0)
    beq.append(1.0)
    row += 1
    neq = row
    for t in range(nr):
        for j in range(4):
            rows.append(row + j); cols.append(9 + 4 * t + j); vals.append(-1.0)
        row += 4
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(row, n))
    b = np.concatenate([np.array(beq), np.zeros(4 * nr)])
    cones = [clarabel.ZeroConeT(neq)] + [clarabel.SecondOrderConeT(4)] * nr
    return A, b, cones, n, neq


def solve_dir(cfg, blocks, built, d, D, tol):
    A, b, cones, n, neq = built
    c = np.zeros(n); c[:9] = -d
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    st.tol_ktratio = min(1e-6, tol)
    st.max_iter = 500
    t0 = time.time()
    sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, A, b, cones, st).solve()
    g = np.array(sol.x[:9])
    z = np.array(sol.z)
    # dual certificate repair
    S = np.zeros((3, 3), complex)
    eps_max = 0.0
    for t, bk in enumerate(blocks):
        y = z[9 * t:9 * t + 9]
        H = wlib.x2h(y)
        mins = []
        for ray in bk:
            B = wlib.perp_basis(cfg.rays[ray])
            C = B.conj().T @ H @ B
            mins.append(np.linalg.eigvalsh((C + C.conj().T) / 2)[0])
        eps = max(0.0, -min(mins))
        eps_max = max(eps_max, eps)
        S += H + eps * np.eye(3)
    lam_raw = float(z[neq - 1])
    M = D + S
    lam_bound = float(np.linalg.eigvalsh((M + M.conj().T) / 2)[-1])
    return {'primal_ext': float(d @ g), 'obj_dual_solver': float(-sol.obj_val_dual), 'lam_raw': lam_raw,
            'upper_bound': lam_bound, 'eps_repair_max': eps_max, 'status': str(sol.status),
            'r_prim': float(sol.r_prim), 'r_dual': float(sol.r_dual), 'iters': int(sol.iterations),
            'time': time.time() - t0, 'g': g.tolist()}


def main():
    jobs = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    tol = float(sys.argv[3])
    mode = sys.argv[4]
    track = {}
    for line in open(TRACK_W):
        dd = json.loads(line)
        track[tuple(dd['idx'])] = dd
    dirs16 = wlib.gellmann16()
    rays = wlib.e57_rays(); bases = wlib.e57_bases(rays)
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line); done.add((tuple(r['idx']), r['k'], r['sign']))
    with open(out, 'a') as f:
        for idx in jobs:
            cfg = wlib.Config(idx, rays, bases)
            blocks = sorted(set(cfg.word_rays(w) for w in itertools.product(range(3), repeat=cfg.m)))
            built = build(cfg, blocks)
            if mode == 'all16':
                sel = dirs16
            else:
                tr = track[tuple(idx)]
                best = max(tr['directions'], key=lambda x: x['ext'])
                sel = [x for x in dirs16 if x[0] == best['k'] and x[1] == best['sign']]
            for (k, s, d) in sel:
                if (tuple(idx), k, s) in done:
                    continue
                D = wlib.x2h(d)
                r = solve_dir(cfg, blocks, built, d, D, tol)
                tr = track[tuple(idx)]
                r_tr = [x['ext'] for x in tr['directions'] if x['k'] == k and x['sign'] == s][0]
                rec = {'idx': list(idx), 'k': k, 'sign': s, 'tol': tol, 'track_ext': r_tr, 'n_blocks': len(blocks)}
                rec.update(r)
                f.write(json.dumps(rec) + '\n'); f.flush()
                print(idx, k, s, 'primal %.3g' % r['primal_ext'], 'UB %.3g' % r['upper_bound'],
                      'track %.3g' % r_tr, r['status'], 'eps %.1g' % r['eps_repair_max'], '%.1fs' % r['time'], flush=True)


if __name__ == '__main__':
    main()
