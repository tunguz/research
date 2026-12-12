#!/usr/bin/env python3
"""Verifier C3: is provisional block 68 realizable inside the FULL admissible region (both state conditions:
Schmidt amplitudes satisfy the strict triangle inequality s1 < s2 + s3, and g_max/g_min <= 676)?
Ravi parametrisation: amplitudes (y+z, x+z, x+y), x,y,z = e^u > 0, so the triangle inequality holds automatically;
G = diag of squared amplitudes; ratio checked afterwards.  Same residuals as num_recheck (own code)."""
import json, os, sys, itertools
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import num_recheck as N
arg = sys.argv[1] if len(sys.argv) > 1 else '68'
nst = int(sys.argv[2]) if len(sys.argv) > 2 else 200
st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
if arg.startswith('pos'):          # positive control: provisional K minus edge D, written posK-D
    kk, dd = map(int, arg[3:].split('-'))
    core = [tuple(map(tuple, e)) for e in st['provisional'][kk]['blocked']]
    core = core[:dd] + core[dd + 1:]
    k = arg
else:
    k = int(arg)
    core = [tuple(map(tuple, e)) for e in st['provisional'][k]['blocked']]
ce, P = N.compress(core)
pb = N.Prob(ce, P, 50.0)
n = pb.n


def amps(u):
    x, y, z = np.exp(u)
    return np.array([y + z, x + z, x + y]), np.array([x, y, z])


def to_z(w):
    a, _ = amps(w[-3:])
    return np.concatenate([w[:-3], np.log(a ** 2)])


def fun(w):
    return pb.fun(to_z(w))


def jac(w):
    zz = to_z(w)
    J = pb.jac(zz)
    a, xyz = amps(w[-3:])
    x, y, z = xyz
    # d log(g_k)/d u_j = 2/a_k * d a_k / d u_j ; a = (y+z, x+z, x+y), d/du_j = e^{u_j} d/dx_j
    D = np.array([[0, y, z], [x, 0, z], [x, y, 0]]) * (2.0 / a)[:, None]
    Jw = np.hstack([J[:, :-3], J[:, -3:] @ D])
    return Jw


found = []
for seed in range(700001, 700001 + nst):
    rng = np.random.default_rng(seed)
    w0 = pb.start(rng)
    w0[-3:] = rng.uniform(-4, 2, size=3)
    try:
        r = least_squares(fun, w0, jac=jac, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=800,
                          x_scale='jac')
    except Exception:
        continue
    f = fun(r.x)
    res = np.abs(f[:pb.npair] + 1j * f[pb.npair:])
    a, _ = amps(r.x[-3:])
    srt = np.sort(a)[::-1]
    rec = {'seed': seed, 'ort': float(res[:pb.nort].max()), 'edge': float(res[pb.nort:].max()),
           'ratio_g': float((srt[0] / srt[2]) ** 2), 'triangle_margin': float((srt[1] + srt[2] - srt[0]) / srt[0])}
    if rec['ort'] < 1e-12 and rec['edge'] < 1e-12:
        V = (r.x[:3 * n] + 1j * r.x[3 * n:6 * n]).reshape(n, 3)
        rec['max_cross_overlap'] = float(max(abs(np.vdot(V[i], V[j])) for i, j in itertools.combinations(range(n), 2)
                                             if i // 3 != j // 3))
        found.append(rec)
        print(json.dumps(rec), flush=True)
        if len(found) >= 5:
            break
best_any = None
out = {'prov': k, 'starts_run': seed - 700000, 'realizations_with_triangle': len(found),
       'realizations': found,
       'admissible (ratio<=676)': [r for r in found if r['ratio_g'] <= 676]}
print(json.dumps({x: out[x] for x in ('prov', 'starts_run', 'realizations_with_triangle')}), flush=True)
print('admissible:', len(out['admissible (ratio<=676)']))
json.dump(out, open(os.path.join(HERE, f'prov{k}_triangle.json'), 'w'), indent=1)
