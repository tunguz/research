import json, numpy as np, sys
sys.path.insert(0, '.')
import indep_real as R, distinct as D
st = json.load(open('../../../state/cegar5x8/results/state.json'))
edges = [tuple(map(tuple, e)) for e in st['cores'][261]]
sc = D.SepCore(edges, [(2, 1), (4, 2)], 0.1)
rng = np.random.default_rng(5); U = R.haar(rng, sc.P); th = rng.uniform(-3, 3, 2)
g, dg = R.state(th, 'box'); r, J = sc.resjac(U, g, dg)
eps = 1e-7; Jn = np.zeros_like(J)
for k in range(sc.n):
    d = np.zeros(sc.n); d[k] = eps
    A = np.einsum('xk,kab->xab', d[:9*sc.P].reshape(sc.P, 9), R.EB)
    U2 = U @ R.cayley(A); g2, _ = R.state(th + d[9*sc.P:], 'box')
    r2 = sc.resid(U2, g2)[0]
    Jn[:, k] = (np.concatenate([r2[:sc.E].real, r2[:sc.E].imag, r2[sc.E:].real]) - r) / eps
print('max jac err', np.abs(J - Jn).max())
