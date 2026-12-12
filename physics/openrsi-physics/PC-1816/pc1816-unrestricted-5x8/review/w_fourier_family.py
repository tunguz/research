#!/usr/bin/env python3
"""Four bases: the standard basis and three Fourier phase copies diag(1, e^{ia}, e^{ib}) F.  Every such basis is
unbiased to the standard one; the complete MUB set is one point of this six-parameter family.  Is W nonempty
anywhere else in the family?  Random phases, and perturbations of the MUB point inside the family.   NUMERICAL."""
import common
import multiprocessing as mp

import numpy as np

w = np.exp(2j * np.pi / 3)
F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]]) / np.sqrt(3)
MUB = np.array([0, 0, 2 * np.pi / 3, 2 * np.pi / 3, 4 * np.pi / 3, 4 * np.pi / 3])


def job(ph):
    import core
    mats = [np.eye(3, dtype=complex)] + [np.diag([1, np.exp(1j * ph[2 * k]), np.exp(1j * ph[2 * k + 1])]) @ F for k in range(3)]
    geo = core.Geo([[M[:, i] for i in range(3)] for M in mats])
    r = core.solve_W(geo, objective='lmin')
    return (r['status'], r.get('t'))


if __name__ == '__main__':
    rng = np.random.default_rng(7)
    sets = {'MUB point': [MUB],
            'uniform random phases (3000)': [rng.uniform(0, 2 * np.pi, 6) for _ in range(3000)],
            'MUB + in-family perturbation 1e-1 (200)': [MUB + 1e-1 * rng.normal(size=6) for _ in range(200)],
            'MUB + in-family perturbation 1e-2 (200)': [MUB + 1e-2 * rng.normal(size=6) for _ in range(200)],
            'MUB + in-family perturbation 1e-3 (200)': [MUB + 1e-3 * rng.normal(size=6) for _ in range(200)]}
    with mp.Pool(8) as pool:
        for name, ts in sets.items():
            res = pool.map(job, ts, chunksize=8)
            cnt = {}
            for st, t in res:
                k = st if t is None else 'nonempty'
                cnt[k] = cnt.get(k, 0) + 1
            print(name, cnt, flush=True)
