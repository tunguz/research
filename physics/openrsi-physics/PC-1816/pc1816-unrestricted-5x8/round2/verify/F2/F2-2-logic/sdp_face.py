#!/usr/bin/env python3
"""Numerical (Clarabel) probe of the face {G in W : G33 = 1/3}: maximise Re/Im G13, Re/Im G23,
and |G12|-type directions subject to G in W, G33 = 1/3 (the lemma forces G11 = G22 = 1/3, G12 = 0;
the claim does not assert G13 = G23 = 0).  Also: tightness of the structured cut on the planes of its word."""
import json, os, sys
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(k, '1')
import numpy as np, scipy.sparse as sp, cvxpy as cp
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sdp_W_lemma import rays_def, plane, hcoords
w = np.exp(2j*np.pi/3); zeta = np.exp(1j*np.pi/3)
bases = rays_def(); rays = [a for B in bases for a in B]
maps = []
for a in rays:
    U = plane(a); e = np.eye(2)
    mats = [U@np.outer(e[0],e[0])@U.conj().T, U@np.outer(e[1],e[1])@U.conj().T,
            U@(np.outer(e[0],e[1])+np.outer(e[1],e[0]))@U.conj().T, U@(1j*np.outer(e[0],e[1])-1j*np.outer(e[1],e[0]))@U.conj().T]
    maps.append(np.column_stack([hcoords(M) for M in mats]))
words = list(product(range(3), repeat=7)); nw = len(words); nb = nw*7
rows, cols, vals = [], [], []
for iw, wd in enumerate(words):
    for x, o in enumerate(wd):
        M = maps[3*x+o]; blk = iw*7+x
        for r in range(9):
            for c in range(4):
                if abs(M[r, c]) > 1e-15:
                    rows.append(iw*9+r); cols.append(blk*4+c); vals.append(M[r, c])
A = sp.csr_matrix((vals, (rows, cols)), shape=(nw*9, nb*4))
Bm = sp.kron(sp.csr_matrix(np.ones((nw, 1))), sp.eye(9)).tocsr()
X = cp.Variable(nb*4); g = cp.Variable(9)
p, q, rr, ri = X[0::4], X[1::4], X[2::4], X[3::4]
cons = [A@X == Bm@g, g[0]+g[1]+g[2] == 1, cp.SOC(p+q, cp.vstack([2*rr, 2*ri, p-q]), axis=0)]
out = []
for name, idx in [('Re G13', 5), ('Im G13', 6), ('Re G23', 7), ('Im G23', 8), ('Re G12', 3), ('Im G12', 4)]:
    for sgn in (1, -1):
        prob = cp.Problem(cp.Maximize(sgn*g[idx]), cons + [g[2] == 1/3])
        v = prob.solve(solver='CLARABEL')
        r = {'objective': ('+' if sgn > 0 else '-')+name, 'status': prob.status, 'value': float(v), 'G': [float(t) for t in g.value]}
        out.append(r); print(json.dumps(r), flush=True)
# relaxed face: G33 <= 1/3 + d, how far can |G13| go (quadratic growth check)
for d in (1e-4, 1e-3, 1e-2):
    prob = cp.Problem(cp.Maximize(g[5]), cons + [g[2] <= 1/3 + d])
    v = prob.solve(solver='CLARABEL')
    r = {'objective': 'max Re G13 s.t. G33 <= 1/3 + %g' % d, 'status': prob.status, 'value': float(v), 'ratio_value^2/d': float(v**2/d)}
    out.append(r); print(json.dumps(r), flush=True)
# tightness of the structured cut H on the planes of its word (0,1,1,1,1,1,1) (table labelling = definition order, u_k)
H = np.array([[-1, zeta, 0], [np.conj(zeta), 0, 0], [0, 0, 1]])
word = (0, 1, 1, 1, 1, 1, 1)
eigs = []
for x, o in enumerate(word):
    U = plane(bases[x][o]); eigs.append([float(t) for t in np.linalg.eigvalsh(U.conj().T@H@U)])
out.append({'structured_cut_plane_eigenvalues_word_0111111': eigs}); print(json.dumps(out[-1]))
json.dump(out, open(sys.argv[1], 'w'), indent=1)
