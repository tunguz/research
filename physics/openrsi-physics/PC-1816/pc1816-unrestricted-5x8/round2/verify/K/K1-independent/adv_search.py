"""Adversarial search for single-input frames whose T5-rule bad set exceeds b5.

Independent of the track's code. Maximizes mu(B)/b5 over rank-one POVMs with K outcomes
(K x 3 isometries, QR-parametrized) with Nelder-Mead from random and structured starts,
then re-evaluates the best frames with fine meridian integration (nphi=20000) and with a
direct Fibonacci-lattice evaluation of r_i(n) <= 1 - a(n) (N=400000).
A ratio clearly above 1 would refute the per-input bound behind T5.
"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import b5, params_to_isometry, frame_vectors, constraints, measure_meridian, measure_fib_direct

SPECTRA = {
    'D0_s3_0.05': (1.0, 1.0, 0.05),
    'D0_s3_0.2': (1.0, 1.0, 0.2),
    'D0_s3_0.5': (1.0, 1.0, 0.5),
    'vertex_5x8': (1.0, 17 / 19, 2 / 19),
    'vertex_4x11': (1.0, 13 / 15, 2 / 15),
    'in_i_a': (1.0, 0.95, 0.12),
    'in_i_b': (1.0, 0.8, 0.3),
    'in_i_c': (1.0, 0.99, 0.02),
    'out_i_a': (1.0, 0.5, 0.2),
    's2eqs3': (1.0, 0.6, 0.6),
}
KS = [3, 4, 5, 6, 8]


def structured_start(K, s, rng, kind):
    """Isometry parameters near E or E' type frames (padded with small random rows)."""
    s1, s2, s3 = s
    if kind == 'Eprime':
        X = np.array([[1, 0, 0], [0, 1 / np.sqrt(2), 1 / np.sqrt(2)], [0, 1 / np.sqrt(2), -1 / np.sqrt(2)]], complex)
    else:
        X = np.array([[1 / np.sqrt(2), 0, 1 / np.sqrt(2)], [1 / np.sqrt(2), 0, -1 / np.sqrt(2)], [0, 1, 0]], complex)
    # Parseval x_i are the rows of X (orthonormal basis); M has rows conj(x_i)
    M = np.conj(X)
    Z = np.zeros((K, 3), complex)
    Z[:3] = M
    Z += 0.05 * (rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3)))
    return np.concatenate([Z.real.ravel(), Z.imag.ravel()])


def objective(x, K, s, nphi):
    M = params_to_isometry(x, K)
    V = frame_vectors(M, s)
    G, C = constraints(V, s)
    return -measure_meridian(G, C, nphi) / b5(s)


def job(args):
    name, K, seed = args
    s = SPECTRA[name]
    rng = np.random.default_rng(seed)
    best = None
    t0 = time.time()
    starts = []
    for r in range(6):
        starts.append(('random', rng.normal(size=6 * K)))
    starts.append(('Eprime', structured_start(K, s, rng, 'Eprime')))
    starts.append(('E', structured_start(K, s, rng, 'E')))
    runs = []
    for kind, x0 in starts:
        res = minimize(objective, x0, args=(K, s, 600), method='Nelder-Mead',
                       options={'maxfev': 5000, 'xatol': 1e-7, 'fatol': 1e-9, 'adaptive': True})
        val = -res.fun
        runs.append({'start': kind, 'ratio_coarse': val})
        if best is None or val > best[0]:
            best = (val, res.x.copy(), kind)
    M = params_to_isometry(best[1], K)
    V = frame_vectors(M, s)
    G, C = constraints(V, s)
    fine = measure_meridian(G, C, 20000)
    fib = measure_fib_direct(V, s, 400000)
    return {'spectrum': name, 's': list(s), 'K': K, 'seed': seed, 'b5': b5(s),
            'best_start': best[2], 'ratio_coarse': best[0],
            'mu_fine_meridian': fine, 'mu_fib_direct': fib,
            'ratio_fine': fine / b5(s), 'ratio_fib': fib / b5(s),
            'parseval_err': float(np.abs(V.T @ V.conj() - np.diag(s)).max()),
            'frame_real': V.real.tolist(), 'frame_imag': V.imag.tolist(),
            'runs': runs, 'seconds': time.time() - t0}


if __name__ == '__main__':
    import multiprocessing as mp
    out = os.path.join(HERE, 'results', 'adv_search.json')
    tasks = [(name, K, 1000 + 17 * i + K) for i, name in enumerate(SPECTRA) for K in KS]
    results = []
    t0 = time.time()
    with mp.get_context('spawn').Pool(2) as pool:
        for r in pool.imap_unordered(job, tasks):
            results.append(r)
            print(f"{r['spectrum']:12s} K={r['K']} ratio coarse={r['ratio_coarse']:.5f} fine={r['ratio_fine']:.6f} "
                  f"fib={r['ratio_fib']:.6f} start={r['best_start']} ({r['seconds']:.0f}s, total {time.time()-t0:.0f}s)", flush=True)
            json.dump({'results': results, 'n_done': len(results), 'n_tasks': len(tasks)}, open(out, 'w'))
    mx = max(results, key=lambda r: r['ratio_fine'])
    summary = {'n_tasks': len(tasks), 'max_ratio_fine': mx['ratio_fine'], 'argmax': [mx['spectrum'], mx['K']],
               'max_ratio_fib': max(r['ratio_fib'] for r in results),
               'per_spectrum_max_fine': {n: max(r['ratio_fine'] for r in results if r['spectrum'] == n) for n in SPECTRA}}
    json.dump({'summary': summary, 'results': results, 'n_done': len(results), 'n_tasks': len(tasks)}, open(out, 'w'))
    print(json.dumps(summary, indent=1))
