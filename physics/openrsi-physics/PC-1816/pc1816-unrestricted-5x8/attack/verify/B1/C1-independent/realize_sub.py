"""Own numerical realizer (scipy least_squares, expm-parametrized unitaries, G = diag(1, e^t1, e^t2)):
tests the 11 one-edge-deleted subgraphs of X4_core000 (numerical minimality check) and X4_core000 itself."""
import json, sys, time
import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

X4 = json.load(open('../../../exact/certify/exact_cegar_X4_state.json'))['cores']
TMAX = 5.0

def unpack(z, P):
    t = TMAX * np.tanh(z[:2])
    g = np.array([1.0, np.exp(t[0]), np.exp(t[1])])
    Us = []
    for x in range(P):
        h = z[2 + 9 * x: 2 + 9 * (x + 1)]
        H = np.zeros((3, 3), complex)
        H[0, 0], H[1, 1], H[2, 2] = h[0], h[1], h[2]
        H[0, 1] = h[3] + 1j * h[4]; H[0, 2] = h[5] + 1j * h[6]; H[1, 2] = h[7] + 1j * h[8]
        H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
        Us.append(expm(1j * H))
    return g, Us

def resid(z, edges, P):
    g, Us = unpack(z, P)
    G = np.diag(g)
    r = []
    for (x, i), (y, j) in edges:
        val = np.conj(Us[x][:, i]) @ G @ Us[y][:, j]
        r += [val.real, val.imag]
    return np.array(r)

def best(edges, P=4, starts=40, seed=0):
    rng = np.random.default_rng(seed)
    bestc, bestz = np.inf, None
    for s in range(starts):
        z0 = rng.normal(size=2 + 9 * P) * 1.5
        sol = least_squares(resid, z0, args=(edges, P), method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        c = float(np.sum(sol.fun ** 2))
        if c < bestc:
            bestc, bestz = c, sol.x
        if bestc < 1e-28:
            break
    g, Us = unpack(bestz, P)
    # min distance between rays of different settings (1 - |<phi,phi'>|^2)
    md = 1.0
    for x in range(P):
        for y in range(x + 1, P):
            ov = np.abs(Us[x].conj().T @ Us[y]) ** 2
            md = min(md, float(np.min(1 - ov)))
    return bestc, g, md

if __name__ == '__main__':
    C = [(tuple(e[0]), tuple(e[1])) for e in X4[0]]
    out = []
    t0 = time.time()
    # full core (run earlier, 24 starts): best residual^2 9.9e-08 with g pinned at the bound e^-5 (see log)
    for k in range(len(C)):
        sub = C[:k] + C[k + 1:]
        c, g, md = best(sub, starts=12, seed=k + 1)
        out.append({'dropped_edge': k, 'edge': C[k], 'residual2': c, 'g': g.tolist(),
                    'g_ratio': float(g.max() / g.min()), 'min_ray_dist': md})
        print(out[-1], f'{time.time()-t0:.0f}s', flush=True)
        json.dump(out, open('logs/realize_sub_X4c0.json', 'w'), indent=1, default=str)
