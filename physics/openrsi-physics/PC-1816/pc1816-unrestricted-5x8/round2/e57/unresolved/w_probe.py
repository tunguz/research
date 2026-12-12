"""Probe W (any shared state) for the orbit: max lambda_min and support
function values in random traceless directions (numerical, Clarabel)."""
import sys, time, json, numpy as np, warnings
warnings.filterwarnings('ignore')
import core
import wset
import cvxpy as cp
eng = core.Engine()
C = eng.C
t = time.time()
G, cons = wset.build_W(C)
print('built W constraints', len(cons), '%.1fs' % (time.time() - t), flush=True)
out = {}
tv = cp.Variable()
prob = cp.Problem(cp.Maximize(tv), cons + [G - tv * np.eye(3) >> 0])
prob.solve(solver=cp.CLARABEL)
Gv = G.value
print('max lambda_min:', prob.status, tv.value, 'G =', np.round(Gv, 6), '%.1fs' % (time.time() - t), flush=True)
out['max_lmin'] = {'status': prob.status, 't': float(tv.value), 'G': [[[z.real, z.imag] for z in row] for row in Gv]}
rng = np.random.default_rng(1)
sup = []
for k in range(int(sys.argv[1]) if len(sys.argv) > 1 else 12):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Z = Z + Z.conj().T
    Z = Z - np.trace(Z).real / 3 * np.eye(3)
    Z = Z / np.linalg.norm(Z)
    p = cp.Problem(cp.Maximize(cp.real(cp.trace(Z @ G))), cons)
    p.solve(solver=cp.CLARABEL)
    Gz = G.value
    d = float(np.linalg.norm(Gz - np.eye(3) / 3))
    ev = np.sort(np.linalg.eigvalsh(Gz))
    print('dir %d: status %s support %.6f  ||G-I/3||_F %.6f eig %s %.0fs' % (k, p.status, p.value, d, np.round(ev, 5), time.time() - t), flush=True)
    sup.append({'Z': [[[z.real, z.imag] for z in row] for row in Z], 'value': float(p.value), 'dist': d, 'eig': ev.tolist(),
                'G': [[[z.real, z.imag] for z in row] for row in Gz]})
out['support'] = sup
json.dump(out, open('w_probe.json', 'w'), indent=1)
