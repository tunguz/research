#!/usr/bin/env python3
"""C4-stress: residual landscape of one core over fixed states G = diag(1, s2^2, s3^2), close to
the triangle edge s2 + s3 = 1 and the 2m edge s3 = 1/26.  For every grid state the least
squared residual over Alice's bases (exactly unitary; independent code) is found with several
LM starts; then a free-state LM over the closed region (delta = 0) from the best points.
Usage: python -B scan_core.py CORE_INDEX [starts]   (index into coincident_state.json)"""
import json, os, sys, time
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import indep_real as IR  # noqa


class Fixed(IR.Prob):
    def __init__(self, edges, P, s2, s3):
        super().__init__(edges, P)
        self.fs2, self.fs3 = s2, s3
        self.n = 18 * P
        self.mres = max(2 * self.E, self.n)

    def vectors(self, Z):
        Zf = np.concatenate([Z, np.zeros((Z.shape[0], 2))], axis=1)
        V, g, _, _ = IR.Prob.vectors(self, Zf)
        g = np.tile(np.array([1.0, self.fs2 ** 2, self.fs3 ** 2]), (Z.shape[0], 1))
        return V, g, np.full(Z.shape[0], self.fs2), np.full(Z.shape[0], self.fs3)


def lmfix(pb, z0, nfev=4000):
    r = least_squares(pb.fun, z0, jac=pb.jac, method='lm', max_nfev=nfev, xtol=3e-16, ftol=3e-16, gtol=3e-16)
    return float(np.sum(r.fun ** 2)), r.x


def main():
    k = int(sys.argv[1])
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    st = json.load(open(os.path.join(IR.TR, 'results/coincident_state.json')))
    C = st['cores'][k]
    ce, P = IR.compress(C)
    rng = np.random.default_rng(k)
    h = 1 / 26
    s3s = [h, 0.040, 0.0425, 0.045, 0.0475, 0.05, 0.055, 0.06, 0.07, 0.08, 0.1, 0.15, 0.25, 0.5]
    slacks = [0.1, 0.03, 0.01, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5, 0.0]
    grid = []
    T0 = time.time()
    bestz = {}
    for s3 in s3s:
        for sl in slacks:
            s2 = 1 - s3 + sl
            if s2 > 1 or s2 < s3:
                continue
            pb = Fixed(ce, P, s2, s3)
            best = (np.inf, None)
            for _ in range(starts):
                c, x = lmfix(pb, rng.normal(size=18 * P))
                if c < best[0]:
                    best = (c, x)
            grid.append({'s2': s2, 's3': s3, 'slack': sl, 'min_res2': best[0]})
            bestz[(s2, s3)] = best[1]
            print(f's3={s3:.4f} slack={sl:.0e} s2={s2:.5f}: min res^2 {best[0]:.3e}', flush=True)
    # also s2 = 1 column (g1 = g2 edge)
    for s3 in s3s:
        pb = Fixed(ce, P, 1.0, s3)
        best = (np.inf, None)
        for _ in range(starts):
            c, x = lmfix(pb, rng.normal(size=18 * P))
            best = min(best, (c, x), key=lambda t: t[0])
        grid.append({'s2': 1.0, 's3': s3, 'slack': s3, 'min_res2': best[0]})
        print(f's3={s3:.4f} s2=1: min res^2 {best[0]:.3e}', flush=True)
    real_inside = [g for g in grid if g['min_res2'] < 1e-20 and g['slack'] > 1e-8]
    out = {'core_index': k, 'it': st['core_info'][k]['it'], 'edges': C, 'grid': grid,
           'grid_realizations_strictly_inside': real_inside, 'time_s': time.time() - T0,
           'track_residual2': st['core_info'][k].get('residual2'), 'track_state': st['core_info'][k].get('state')}
    json.dump(out, open(os.path.join(HERE, f'scan_core_{k}.json'), 'w'), indent=1)
    print('strictly-inside grid realizations:', len(real_inside), 'time', time.time() - T0)


if __name__ == '__main__':
    main()
