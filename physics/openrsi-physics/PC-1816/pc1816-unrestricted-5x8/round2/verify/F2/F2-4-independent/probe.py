import json, sys, itertools
import numpy as np
from indep import Model, hm, hv, SW
from scipy.optimize import nnls
U = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data/'
M = Model()
r = json.load(open('duals_check.json'))
tag = sys.argv[1]
d = json.load(open(U + 'fixed_%s.json' % tag))
G = hm(d['G_hvec'])
T = r[tag]['argmax_T']
mu = d['mu']
print('T', T, 'mu', [mu[str(w)] for w in T], 'sum', sum(mu[str(w)] for w in T))
print('words', [M.words[w] for w in T])
E = (1 << M.ng) - 1
for w in T: E &= M.elig[w]
L, P = M.gens(E)
print('lines', L, 'planes', P)
print('dist', M.dist(E, G))
# explicit decomposition via NNLS (lines only) and residual
if L:
    A = M.Lcol[:, L]
    x, rn = nnls(A, SW * hv(G), maxiter=5000)
    print('nnls residual', rn, 'coeffs', {L[i]: round(x[i], 6) for i in range(len(L)) if x[i] > 1e-12})
    X = sum(x[i] * np.outer(M.lines[L[i]], M.lines[L[i]].conj()) for i in range(len(L)))
    print('||G - X||_F', np.linalg.norm(G - X))
    for i in range(len(L)):
        if x[i] > 1e-12:
            v = M.lines[L[i]]
            print(' line', L[i], 'inc rays', M.line_inc[L[i]], [M.slot[s] for s in M.line_inc[L[i]]], 'v', np.round(v, 4))
# check each word of T is hit by each used line
for w in T:
    for i in range(len(L)):
        if x[i] > 1e-12:
            assert M.gen_mask[L[i], w]
print('every used line hits every word of T: OK')
# do the used lines' rays: orthogonality check directly
for i in range(len(L)):
    if x[i] > 1e-12:
        v = M.lines[L[i]]
        for w in T:
            word = M.words[w]
            ok = [abs(np.vdot(M.bases[xx][o], v)) for xx, o in enumerate(word)]
            assert min(ok) < 1e-9, (w, ok)
print('direct orthogonality OK')
