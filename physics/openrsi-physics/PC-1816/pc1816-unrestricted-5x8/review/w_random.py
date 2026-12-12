#!/usr/bin/env python3
"""Is W-nonemptiness an open condition or a rigid one?
(a) Haar-random m-tuples of bases, m = 4..7;  (b) random unitary perturbations exp(i eps H) of every basis of the
four MUBs and of Cabello's five.  Reports how many configurations have W nonempty.   NUMERICAL (track N's SOCP)."""
import common
import multiprocessing as mp

import numpy as np
import scipy.linalg as sl


def haar(rng):
    Z = (rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))) / np.sqrt(2)
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / abs(np.diag(R)))


def job(arg):
    kind, m, eps, seed = arg
    import core
    rng = np.random.default_rng(seed)
    if kind == 'haar':
        mats = [np.eye(3, dtype=complex)] + [haar(rng) for _ in range(m - 1)]
    else:
        idx = {'mub': common.MUB4, 'cab': common.CABELLO5}[kind]
        mats = []
        for b in core.alice_from('e57', idx):
            M = np.array(b, dtype=complex).T
            M = M / np.linalg.norm(M, axis=0)
            Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            H = (Z + Z.conj().T) / 2
            mats.append(sl.expm(1j * eps * H) @ M)
    geo = core.Geo([[M[:, i] for i in range(3)] for M in mats])
    r = core.solve_W(geo, objective='lmin')
    return (r['status'], r.get('t'))


if __name__ == '__main__':
    tasks = {
        'haar m=4 (2000)': [('haar', 4, 0, s) for s in range(2000)],
        'haar m=5 (600)': [('haar', 5, 0, s) for s in range(600)],
        'haar m=6 (200)': [('haar', 6, 0, s) for s in range(200)],
        'haar m=7 (60)': [('haar', 7, 0, s) for s in range(60)],
        'MUB4 eps=0': [('mub', 4, 0.0, 0)],
        'MUB4 eps=1e-1 (40)': [('mub', 4, 1e-1, s) for s in range(40)],
        'MUB4 eps=1e-2 (40)': [('mub', 4, 1e-2, s) for s in range(40)],
        'MUB4 eps=1e-3 (40)': [('mub', 4, 1e-3, s) for s in range(40)],
        'Cabello5 eps=1e-2 (40)': [('cab', 5, 1e-2, s) for s in range(40)],
        'Cabello5 eps=1e-1 (40)': [('cab', 5, 1e-1, s) for s in range(40)],
        'Cabello5 eps=3e-1 (40)': [('cab', 5, 3e-1, s) for s in range(40)],
    }
    with mp.Pool(8) as pool:
        for name, ts in tasks.items():
            res = pool.map(job, ts, chunksize=4)
            cnt = {}
            for st, t in res:
                k = st if t is None else 'nonempty'
                cnt[k] = cnt.get(k, 0) + 1
            ts_ = [t for st, t in res if t is not None]
            extra = ' lambda_min(G) over the nonempty ones: [%.4f, %.4f]' % (min(ts_), max(ts_)) if ts_ else ''
            print('%s: %s%s' % (name, cnt, extra), flush=True)
