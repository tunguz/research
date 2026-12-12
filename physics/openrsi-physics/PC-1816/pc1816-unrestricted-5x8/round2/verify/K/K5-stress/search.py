#!/usr/bin/env python3
"""K5 stress test: adversarial maximisation of the pdF bad-set measure (NUMERICAL, negative-search).

Complete family for one input with K distinct top-block outcomes: K x 2 isometry Q (QR of a free complex
K x 2 matrix), w_i = (sqrt(s1) conj Q_i1, sqrt(s2) conj Q_i2) (so sum w w^dag = diag(s1,s2)), q = s3*softmax(u),
each outcome doubled (w_i, +-sqrt q_i)/sqrt2 so that the frame resolves diag(s).  Only (p_i, h_i, q_i) enter
the bad set, so this is complete for <= K outcomes.  Objective: smoothed bad fraction on a randomly rotated
Fibonacci grid, L-BFGS-B with a decreasing smoothing schedule; final value on a 200k grid; candidates are
re-evaluated exactly (z-slices, measure.py) by analyse.py.

Usage: search.py <tag> [nproc]   tasks are appended to results/search_<tag>.jsonl (checkpoint per task).
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def setenv():
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'


setenv()
import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402

sys.path.insert(0, HERE)
import measure as M  # noqa: E402

Y5 = (2.0 / 3.0) * (np.sqrt(39.0) - 6.0)
SPECTRA = {
    'v5x8': [1.0, 17 / 19, 2 / 19],          # T5 vertex for k=5 (claimed best = band 19/160)
    'v4x11': [1.0, 13 / 15, 2 / 15],         # T5 vertex for k=4 (claimed best = band 5/32)
    'cv5': [1.0, 1 - Y5, Y5],                # conjectural vertex k=5: band value exactly 1/5
    'mid': [1.0, 0.95, 0.08],                # skipped by the track (spectrum 3)
    'mid2': [1.0, 0.99, 0.05],               # skipped by the track (spectrum 4)
    'in15': [1.0, 0.90, 0.15],               # interior of (i), below conjectural vertex region? (band < 1/5)
    'ctrl_out': [1.0, 0.70, 0.05],           # positive control: non-band optimum ~0.1393 (outside (i))
    'ctrl_eq': [1.0, 1.0, 0.20],             # positive control: band attains the T5 bound 0.2
}


def params_to_data(x, K, s):
    Z = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    Qm, _ = np.linalg.qr(Z)
    W = np.array([np.sqrt(s[0]), np.sqrt(s[1])])[None, :] * Qm.conj()
    u = x[4 * K:5 * K]
    e = np.exp(u - u.max())
    q = s[2] * e / e.sum()
    w1, w2 = W[:, 0], W[:, 1]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    X = np.conj(w1) * w2
    P = np.stack([2 * X.real, 2 * X.imag, np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    return p, P, q


def smooth_obj(x, K, s, G, th, tau):
    p, P, q = params_to_data(x, K, s)
    r = (p[None, :] + G @ P.T) / (2 * (p + q)[None, :] + 1e-300)
    m = r.max(axis=1) - th
    return -float(np.mean(1.0 / (1.0 + np.exp(np.clip(m / tau, -60, 60)))))


def seed_x(K, kind, rng):
    if kind == 'random':
        return rng.normal(size=5 * K)
    if kind == 'band':        # near band frame E' (q on the -z outcome)
        Z = np.zeros((K, 2)); Z[0, 0] = Z[1, 1] = 1.0
        u = np.full(K, -5.0); u[1] = 5.0
        return np.concatenate([Z.ravel(), np.zeros(2 * K), u]) + 0.3 * rng.normal(size=5 * K)
    if kind == 'bandx':       # band plus small extra outcomes in random directions with random q share
        Z = 0.25 * rng.normal(size=(K, 2)); Z[0, 0] += 1.0; Z[1, 1] += 1.0
        Zi = 0.25 * rng.normal(size=(K, 2))
        u = rng.normal(size=K); u[1] += 2.0
        return np.concatenate([Z.ravel(), Zi.ravel(), u])
    if kind == 'mix':         # random unitary mixing of the band rows (V-shapes etc.)
        A = rng.normal(size=(K, K)) + 1j * rng.normal(size=(K, K))
        U, _ = np.linalg.qr(A)
        Z = U[:, :2]
        u = rng.normal(size=K) * 2
        return np.concatenate([Z.real.ravel(), Z.imag.ravel(), u])
    raise ValueError(kind)


def run_task(task):
    setenv()
    tag, K, kind, idx = task
    s = np.array(SPECTRA[tag])
    rng = np.random.default_rng(abs(hash((tag, K, kind, idx))) % (2 ** 32))
    t0 = time.time()
    x = seed_x(K, kind, rng)
    rot = rng.uniform(0, 2 * np.pi)
    Gc = M.fib_grid(2500, rotate=rot)
    Gm = M.fib_grid(6000, rotate=rot + 1.3)
    thc, thm = M.theta(s, Gc[:, 2]), M.theta(s, Gm[:, 2])
    for tau, G, th, it in ((3e-2, Gc, thc, 150), (1e-2, Gc, thc, 150), (3e-3, Gm, thm, 150), (1e-3, Gm, thm, 150)):
        o = minimize(smooth_obj, x, args=(K, s, G, th, tau), method='L-BFGS-B',
                     options=dict(maxiter=it, maxfun=it * (5 * K + 2) * 3))
        x = o.x
    # short derivative-free polish at the sharpest smoothing
    o = minimize(smooth_obj, x, args=(K, s, Gm, thm, 1e-3), method='Powell',
                 options=dict(maxiter=4, xtol=1e-6, ftol=1e-10))
    x = o.x
    p, P, q = params_to_data(x, K, s)
    Gf = M.fib_grid(200000, rotate=0.37)
    val = M.grid_measure(p, P, q, s, Gf)
    return dict(tag=tag, s=list(s), K=K, kind=kind, idx=idx, grid200k=val, band=M.band_value(s),
                bound=M.pdF_bound(s), sec=time.time() - t0,
                p=p.tolist(), P=P.tolist(), q=q.tolist())


def tasks_for(tag, Ks, kinds):
    return [(tag, K, kind, i) for K in Ks for i, kind in enumerate(kinds)]


def main():
    tag = sys.argv[1]
    nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    plan = {
        'controls': tasks_for('ctrl_out', (2, 3, 5), ('random', 'random', 'mix'))
        + tasks_for('ctrl_eq', (2, 4), ('random', 'mix')),
        'main': tasks_for('v5x8', (2, 3, 4, 5, 6, 8, 10, 12), ('random',) * 8 + ('bandx', 'bandx', 'mix', 'mix', 'band'))
        + tasks_for('cv5', (2, 3, 4, 5, 6, 8, 10, 12), ('random',) * 8 + ('bandx', 'bandx', 'mix', 'mix', 'band')),
        'deep': tasks_for('v5x8', (3, 4, 5), ('random',) * 24 + ('mix',) * 6)
        + tasks_for('cv5', (3, 4, 5), ('random',) * 24 + ('mix',) * 6),
        'extra': tasks_for('v4x11', (2, 3, 4, 6, 8), ('random',) * 5 + ('bandx', 'mix', 'mix'))
        + tasks_for('mid', (2, 3, 4, 6, 8), ('random',) * 5 + ('bandx', 'mix', 'mix'))
        + tasks_for('mid2', (2, 3, 4, 6, 8), ('random',) * 5 + ('bandx', 'mix', 'mix'))
        + tasks_for('in15', (2, 3, 4, 6, 8), ('random',) * 5 + ('bandx', 'mix', 'mix')),
    }[tag]
    out = os.path.join(HERE, 'results', 'search_%s.jsonl' % tag)
    done = set()
    if os.path.exists(out):
        for line in open(out):
            d = json.loads(line)
            done.add((d['tag'], d['K'], d['kind'], d['idx']))
    plan = [t for t in plan if t not in done]
    print('tasks to run', len(plan), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    with ctx.Pool(nproc) as pool, open(out, 'a') as fh:
        for res in pool.imap_unordered(run_task, plan):
            fh.write(json.dumps(res) + '\n')
            fh.flush()
            print('%7.1fs %-8s K=%-2d %-6s grid=%.6f band=%.6f bound=%.6f ratio_band=%.4f (%.1fs)' % (
                time.time() - t0, res['tag'], res['K'], res['kind'], res['grid200k'], res['band'],
                res['bound'], res['grid200k'] / max(res['band'], 1e-300), res['sec']), flush=True)


if __name__ == '__main__':
    main()
