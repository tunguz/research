import json, time, numpy as np, sys
sys.path.insert(0, '.')
import indep_real as R
st = json.load(open('../../../state/cegar5x8/results/state.json'))
C = st['cores'][12]
core = R.Core([tuple(map(tuple, e)) for e in C])
rng = np.random.default_rng(1)
U = R.haar(rng, core.P); th = rng.uniform(-3, 3, 2)
for mode in ('box', 'region'):
    g, dg = R.state(th, mode)
    r, J = core.resjac(U, g, dg)
    eps = 1e-7
    Jn = np.zeros_like(J)
    for k in range(core.n):
        d = np.zeros(core.n); d[k] = eps
        A = np.einsum('xk,kab->xab', d[:9*core.P].reshape(core.P, 9), R.EB)
        U2 = U @ R.cayley(A); th2 = th + d[9*core.P:]
        g2, _ = R.state(th2, mode)
        r2 = core.resid(U2, g2)[0]
        Jn[:, k] = (np.concatenate([r2.real, r2.imag]) - r) / eps
    print(mode, 'max jac err', np.abs(J - Jn).max(), 'scale', np.abs(J).max())
# unitary check of cayley
A = np.einsum('xk,kab->xab', rng.normal(size=(core.P, 9)), R.EB)
Cm = R.cayley(A); print('cayley unitary err', np.abs(Cm.conj().transpose(0,2,1) @ Cm - np.eye(3)).max())
I = np.eye(3); print('cayley formula err', np.abs(Cm - (I - A) @ np.linalg.inv(I + A)).max())
t0 = time.time()
for mode in ('box', 'region'):
    best, n, sols = R.search(core, mode, 20, 123, stop_first=False)
    print(mode, 'found', n, 'best cost %.2e' % best['cost'], 'slack', best['slack'], 'iters', best['iters'], 'time %.2f' % (time.time() - t0))
    if sols:
        print('  slacks', [round(s['slack'], 3) for s in sols], 'minray_edges', ['%.1e' % s['min_ray_dist_edges'] for s in sols], 'sigmin', ['%.1e' % s['J_sigma_min'] for s in sols])
