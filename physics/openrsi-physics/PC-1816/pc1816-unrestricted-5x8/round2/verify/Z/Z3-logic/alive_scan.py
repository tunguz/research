#!/usr/bin/env python3
"""NUMERICAL side check for claim Z3: distance from I (trace-3 normalization)
to the single-word cone K_w = sum_{a in w} PSD(a^perp), for every word of a
class representative.  dist(I, K_w) = -min{ tr H : B_a^dag H B_a >= 0 (a in w),
||H||_F <= 1 }  (conic duality), solved as an SOCP with Clarabel directly
(2x2 Hermitian PSD written as a 4-dim second-order cone).
Purpose: (i) check that the 16 classes without a dead certificate have no word
at positive distance (so 147 is the exact number of classes dead at I, up to
numerics); (ii) sanity: the certified dead word of every dead class has
positive distance.
Usage: alive_scan.py OUTFILE CLASS [CLASS ...]
"""
import json
import os
import sys
import itertools

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np
import scipy.sparse as sp
import clarabel

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
PC = os.path.join(ROOT, 'round2', 'phasecopy')
FAMD = os.path.join(ROOT, 'attack', 'povm', 'families', 'data')

# basis of Hermitian 3x3: x -> H
EB = []
for i in range(3):
    E = np.zeros((3, 3), complex); E[i, i] = 1; EB.append(E)
for (i, j) in [(0, 1), (0, 2), (1, 2)]:
    E = np.zeros((3, 3), complex); E[i, j] = 1; E[j, i] = 1; EB.append(E)
    E = np.zeros((3, 3), complex); E[i, j] = 1j; E[j, i] = -1j; EB.append(E)
FROB = np.array([1, 1, 1] + [2 ** 0.5] * 6)


def nrm(v):
    return v / np.linalg.norm(v)


def perp(a):
    a = nrm(a)
    M = np.eye(3) - np.outer(a, a.conj())
    w, V = np.linalg.eigh(M)
    return V[:, w > 0.5]          # 3x2 orthonormal basis of a^perp


def soc_rows(a):
    B = perp(a)
    rows = np.zeros((4, 9))
    for k, E in enumerate(EB):
        C = B.conj().T @ E @ B
        p, r, q = C[0, 0].real, C[1, 1].real, C[0, 1]
        rows[:, k] = [p + r, p - r, 2 * q.real, 2 * q.imag]
    return rows


def dist_I(rowlist):
    # variables x (9). minimize tr H subject to s = -M x in SOC4 per ray, (1, FROB*x) in SOC10
    q = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], float)
    A_blocks, b_blocks, cones = [], [], []
    for R in rowlist:
        A_blocks.append(-R); b_blocks.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
    A_blocks.append(np.vstack([np.zeros((1, 9)), -np.diag(FROB)]))
    b_blocks.append(np.concatenate([[1.0], np.zeros(9)])); cones.append(clarabel.SecondOrderConeT(10))
    A = sp.csc_matrix(np.vstack(A_blocks)); b = np.concatenate(b_blocks)
    Pm = sp.csc_matrix((9, 9))
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(Pm, q, A, b, cones, st).solve()
    return -sol.obj_val, str(sol.status)


def distinct(al, tol=1e-8):
    out = []
    for B in al:
        B = [nrm(v) for v in B]
        if not any(all(any(abs(abs(np.vdot(u, v)) - 1) < tol for v in C) for u in B) for C in out):
            out.append(B)
    return out


def main():
    outf = sys.argv[1]
    cls = [int(x) for x in sys.argv[2:]]
    classes = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    z6 = {c['name']: c for c in json.load(open(os.path.join(FAMD, 'cfg_eis.json'))) if ':Z6c_' in c['name']}
    res = {}
    for k in cls:
        cl = classes[k]
        al = distinct([[np.array([complex(*z) for z in v]) for v in B] for B in z6[cl['rep']]['alice']])
        assert len(al) == cl['m']
        R = [[soc_rows(a) for a in B] for B in al]
        dpath = os.path.join(PC, 'certs', 'dead_c%03d.json' % k)
        rec = {'rep': cl['rep'], 'm': len(al)}
        if os.path.exists(dpath):
            w = json.load(open(dpath))['word']
            d, s = dist_I([R[x][o] for x, o in enumerate(w)])
            rec['certified_dead_word_dist'] = d
            rec['certified_dead_word_status'] = s
        else:
            ds = []
            stat = set()
            for w in itertools.product(range(3), repeat=len(al)):
                d, s = dist_I([R[x][o] for x, o in enumerate(w)])
                ds.append(d); stat.add(s)
            ds = np.array(ds)
            rec.update({'n_words': len(ds), 'max_dist': float(ds.max()), 'n_dist_gt_1e-6': int((ds > 1e-6).sum()),
                        'n_dist_gt_1e-4': int((ds > 1e-4).sum()), 'statuses': sorted(stat)})
        res[k] = rec
        print(k, json.dumps(rec), flush=True)
        json.dump(res, open(outf, 'w'), indent=1)


if __name__ == '__main__':
    main()
