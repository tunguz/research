#!/usr/bin/env python3
"""Verifier C3: explicit numerical realization of provisional block 68 inside the admissible region, saved with
its data; residuals re-evaluated (a) directly in numpy and (b) with the archived nonmax/real3.Problem residual
function (the track's own formulation, used read-only), after mapping G to real3's diag(1, e^s1, e^s2), s=7 tanh t."""
import json, os, sys, itertools
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import num_recheck as N
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax')
import real3
k = int(sys.argv[1]) if len(sys.argv) > 1 else 68
rmax = float(sys.argv[2]) if len(sys.argv) > 2 else 400.0
st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
core = [tuple(map(tuple, e)) for e in st['provisional'][k]['blocked']]
ce, P = N.compress(core)
assert P == 5 and ce == core
pb = N.Prob(ce, P, np.log(rmax) / 2)
best = None
for seed in range(300001, 300061):
    ort, edg, ratio, z = pb.solve(seed)
    if ort < 1e-13 and edg < 1e-13:
        V, s = pb.unpack(z)
        ovl = max(abs(np.vdot(V[a], V[b])) for a, b in itertools.combinations(range(15), 2) if a // 3 != b // 3)
        if best is None or ovl < best[0]:
            best = (ovl, z, ratio, seed)
ovl, z, ratio, seed = best
V, s = pb.unpack(z)
g = np.exp(s)
# (a) direct residuals
M = [V[3 * x:3 * x + 3] for x in range(5)]
orth = max(np.abs(Mx.conj() @ Mx.T - np.eye(3)).max() for Mx in M)
edge_raw = max(abs(np.vdot(V[3 * u[0] + u[1]], g * V[3 * v[0] + v[1]])) for u, v in core)
# (b) real3's residual function with g normalised to g[0] = 1 (any diagonal order works: |ln(g_i/g_0)| < 7 needed)
gn = g / g[0]
sv = np.log(gn[1:])
assert np.all(np.abs(sv) < 7.0)
t = np.arctanh(sv / 7.0)
real3.SMAX = 7.0
pr = real3.Problem(5, core)
zr = np.concatenate([V.real.ravel(), V.imag.ravel(), t])
cost_real3 = float(np.sum(pr.fun(zr) ** 2))
# eigen-structure / ray distinctness
pairs = sorted(((abs(np.vdot(V[a], V[b])), (a // 3, a % 3), (b // 3, b % 3)) for a, b in itertools.combinations(range(15), 2)
                if a // 3 != b // 3), reverse=True)[:3]
out = {'prov': k, 'rmax_box': rmax, 'seed': seed, 'edges': [[list(u), list(v)] for u, v in core],
       'G_diag': g.tolist(), 'G_ratio': float(g.max() / g.min()),
       'alice_vectors_re': V.real.tolist(), 'alice_vectors_im': V.imag.tolist(),
       'max_orthonormality_error': float(orth), 'max_edge_residual_raw': float(edge_raw),
       'max_edge_residual_normalised': float(N.Prob(ce, P, 10).fun(z).__abs__().max()),
       'real3_cost_at_this_point(SMAX7)': cost_real3, 'real3_TOL': real3.TOL,
       'largest_cross_setting_overlaps': [[float(o), list(a), list(b)] for o, a, b in pairs]}
print(json.dumps({x: out[x] for x in out if not x.startswith('alice')}, indent=1))
json.dump(out, open(os.path.join(HERE, f'prov{k}_realization_r{int(rmax)}.json'), 'w'), indent=1)
