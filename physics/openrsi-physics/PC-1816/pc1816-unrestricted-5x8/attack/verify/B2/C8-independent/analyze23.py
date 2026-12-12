#!/usr/bin/env python3
"""Core 23 dropped below the absolute tolerance (residual^2 < 1e-20) in the S = 9 scan.  Is that a genuine
realization (would contradict its exact certificate) or a near-solution of a degenerating family?

1. reproduce the S = 9 run (same seeds as run_real.run_task), keep the best start;
2. report g, per-equation residuals and normalized steered-vector cosines on the edges;
3. freeze G at the found value and polish the bases alone (LM, 20000 evaluations): a genuine solution at
   that (non-degenerate) G converges to ~1e-30; a near-solution stalls;
4. polish with G free at S = 9 (continuation) and at S = 8, 10, 12, 14 started from the found point.
"""
import json
import os
import sys

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import myreal as M  # noqa: E402
from run_real import edges_from_json  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))


def main():
    k, S = 23, 9.0
    cores = [edges_from_json(c) for c in json.load(open(os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')))['cores']]
    C = cores[k]
    ce, Pc = M.compress(C)
    best = None
    for s in range(16):
        seed = 31_000_000 + 100_000 * k + 1000 * 0 + int(S) * 7 + s * 3
        pb = M.Prob(Pc, ce, S, 'lm')
        rng = np.random.default_rng(seed)
        z0 = pb.start(rng)
        res = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=1500)
        c = float(np.sum(res.fun ** 2))
        if best is None or c < best[0]:
            best = (c, res.x, s)
    c, z, s = best
    pb = M.Prob(Pc, ce, S, 'lm')
    V, g, l, _ = pb.unpack(z)
    out = {'core': k, 'S': S, 'best_start': s, 'residual2': c, 'l': l.tolist(), 'g': g.tolist()}
    # per-equation diagnostics
    G = np.diag(g)
    cos = []
    for (x, i), (y, j) in ce:
        a, b = V[3 * x + i], V[3 * y + j]
        num = abs(np.conj(a) @ G @ b)
        den = np.sqrt((np.conj(a) @ G @ a).real * (np.conj(b) @ G @ b).real)
        cos.append(float(num / den))
    out['edge_abs_residuals'] = [float(abs(np.conj(V[3 * x + i]) @ G @ V[3 * y + j])) for (x, i), (y, j) in ce]
    out['edge_normalized_cosines'] = cos
    out['orthonormality_error'] = float(max(np.abs(V[3 * x:3 * x + 3].conj() @ V[3 * x:3 * x + 3].T - np.eye(3)).max()
                                          for x in range(Pc)))
    Vn = V / np.linalg.norm(V, axis=1, keepdims=True)
    ov = np.abs(Vn.conj() @ Vn.T)
    out['max_cross_overlap'] = float(max(ov[a, b] for a in range(3 * Pc) for b in range(3 * Pc) if a // 3 < b // 3))
    out['min_abs_component'] = float(np.abs(V).min())

    # 3. freeze G: unknowns are the bases only
    nv = 6 * pb.N

    def fun_fixed(v):
        return pb.fun(np.concatenate([v, z[nv:]]))

    def jac_fixed(v):
        return pb.jac(np.concatenate([v, z[nv:]]))[:, :nv]

    r = least_squares(fun_fixed, z[:nv], jac=jac_fixed, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15,
                      max_nfev=20000)
    out['fixed_G_polish_residual2'] = float(np.sum(r.fun ** 2))
    out['fixed_G_polish_nfev'] = int(r.nfev)
    # 4. continuation in S from the found point (map l to the new parametrisation)
    cont = {}
    for S2 in (8.0, 9.0, 10.0, 12.0, 14.0):
        pb2 = M.Prob(Pc, ce, S2, 'lm')
        t = np.arcsin(np.clip(l / S2, -1 + 1e-12, 1 - 1e-12))
        z2 = np.concatenate([z[:nv], t])
        r2 = least_squares(pb2.fun, z2, jac=pb2.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        V2, g2, l2, _ = pb2.unpack(r2.x)
        cont[str(S2)] = {'residual2': float(np.sum(r2.fun ** 2)), 'l': l2.tolist(),
                         'g_ratio_log': float(np.log(g2).max() - np.log(g2).min())}
    out['continuation'] = cont
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, 'analyze23.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
