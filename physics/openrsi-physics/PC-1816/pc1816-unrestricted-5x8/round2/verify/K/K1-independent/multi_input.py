"""Independent multi-input companion for T5 (numerical).

At spectra just outside T5 (k * b5 = 1/(1+slack) < 1) build k frames for party P
(structured near-extremal frames E', E rotated about z, locally optimized frames, random
frames) and l frames for party Q (random and structured), then:
  * find a common ray n on a Fibonacci lattice where every P input has an outcome with
    r > 1 - a(n) (the union of the P bad sets must not cover the sphere);
  * select P's argmax and Q's argmax outcomes and check every P-Q pair is non-orthogonal,
    reporting the minimal Born probability |v_P^dag v_Q|^2 (state normalized: sum s_i^2 = 1).
Also records the lattice measure of the union of P's bad sets (must be < 1).
"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import b5, random_isometry, params_to_isometry, frame_vectors, constraints, measure_meridian, fib_sphere, r_values


def zrot(V, psi, chi):
    U = np.diag([1, np.exp(1j * psi), np.exp(1j * chi)])
    return V @ U.T          # v -> U v (rows are vectors)


def su2_top(V, rng):
    A = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    Q, R = np.linalg.qr(A)
    U = np.eye(3, dtype=complex)
    U[:2, :2] = Q
    return V @ U.T


def Eprime(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1), 0, 0], [0, np.sqrt(s2 / 2), np.sqrt(s3 / 2)], [0, np.sqrt(s2 / 2), -np.sqrt(s3 / 2)]], complex)


def Eframe(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1 / 2), 0, np.sqrt(s3 / 2)], [np.sqrt(s1 / 2), 0, -np.sqrt(s3 / 2)], [0, np.sqrt(s2), 0]], complex)


def local_opt_frame(s, K, rng, nphi=600, maxfev=3000):
    def obj(x):
        V = frame_vectors(params_to_isometry(x, K), s)
        G, C = constraints(V, s)
        return -measure_meridian(G, C, nphi)
    best = None
    for _ in range(3):
        res = minimize(obj, rng.normal(size=6 * K), method='Nelder-Mead', options={'maxfev': maxfev, 'adaptive': True})
        if best is None or res.fun < best.fun:
            best = res
    return frame_vectors(params_to_isometry(best.x, K), s)


def spectrum_outside_T5(k, Delta, slack):
    """s1=1, s2=1-Delta; choose s3 with k*b5 = 1/(1+slack) (solve monotone equation)."""
    lo, hi = 0.0, 1 - Delta
    target = 1 / (1 + slack)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if k * b5((1.0, 1 - Delta, mid)) < target:
            lo = mid
        else:
            hi = mid
    return (1.0, 1 - Delta, lo)


def run_case(k, l, Delta, slack, seed, pts):
    rng = np.random.default_rng(seed)
    s = spectrum_outside_T5(k, Delta, slack)
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    # P frames
    Pf = []
    opt = local_opt_frame(s, 3, rng)
    for j in range(k):
        kind = j % 4
        if kind == 0:
            V = Eprime(s)
        elif kind == 1:
            V = Eframe(s)
        elif kind == 2:
            V = opt.copy()
        else:
            V = frame_vectors(random_isometry(int(rng.integers(3, 7)), rng), s)
        V = zrot(V, rng.uniform(0, 2 * np.pi), rng.uniform(0, 2 * np.pi))
        if Delta == 0:
            V = su2_top(V, rng)
        Pf.append(V)
    Qf = []
    for j in range(l):
        if j % 3 == 0:
            V = zrot(Eprime(s), rng.uniform(0, 2 * np.pi), rng.uniform(0, 2 * np.pi))
        else:
            V = frame_vectors(random_isometry(int(rng.integers(3, 9)), rng), s)
        Qf.append(V)
    for V in Pf + Qf:
        assert np.abs(V.T @ V.conj() - np.diag(s)).max() < 1e-12
    a = (S + Dl * pts[:, 2]) / (2 * T)
    margins = []
    badcount = np.zeros(len(pts), int)
    mu_single = []
    for V in Pf:
        r = r_values(V, pts)
        mx = r.max(axis=1)
        margins.append(mx - (1 - a))
        badcount += (mx <= 1 - a)
        G, C = constraints(V, s)
        mu_single.append(measure_meridian(G, C, 4000))
    margins = np.array(margins)
    union_bad = float(np.mean(badcount > 0))
    good_margin = margins.min(axis=0)
    idx = int(np.argmax(good_margin))
    n = pts[idx:idx + 1]
    found = bool(good_margin[idx] > 0)
    # selection and non-orthogonality
    norm = np.sqrt(np.sum(np.square(s)))           # state normalization: amplitudes s/norm
    minp, min_cos = np.inf, np.inf
    picksP = [V[int(np.argmax(r_values(V, n)[0]))] for V in Pf]
    picksQ = [V[int(np.argmax(r_values(V, n)[0]))] for V in Qf]
    for x in picksP:
        for yv in picksQ:
            ip = abs(np.vdot(yv, x))
            minp = min(minp, ip ** 2 / norm ** 2)
            min_cos = min(min_cos, ip / (np.linalg.norm(x) * np.linalg.norm(yv)))
    return {'k': k, 'l': l, 'Delta': Delta, 'slack': slack, 's': list(s), 'k_b5': k * b5(s),
            'sum_mu_single_meridian': float(sum(mu_single)), 'max_mu_single_over_b5': float(max(mu_single) / b5(s)),
            'union_bad_lattice': union_bad, 'good_n_found': found, 'best_margin': float(good_margin[idx]),
            'min_born_prob': float(minp), 'min_normalized_overlap': float(min_cos),
            'success': bool(found and minp > 0)}


def job(args):
    return run_case(*args)


if __name__ == '__main__':
    import multiprocessing as mp
    pts = fib_sphere(200000)
    tasks = []
    seed = 5000
    for k, l in [(4, 11), (5, 8), (6, 7), (7, 6), (4, 10)]:
        for Delta in [0.0, 0.02, 0.06, 0.12]:
            for slack in [1e-3, 1e-2]:
                seed += 1
                tasks.append((k, l, Delta, slack, seed, pts))
    out = os.path.join(HERE, 'results', 'multi_input.json')
    results = []
    t0 = time.time()
    with mp.get_context('spawn').Pool(2) as pool:
        for r in pool.imap_unordered(job, tasks):
            results.append(r)
            print(f"k={r['k']} l={r['l']} D={r['Delta']} slack={r['slack']} kb5={r['k_b5']:.5f} sum_mu={r['sum_mu_single_meridian']:.4f} "
                  f"union={r['union_bad_lattice']:.4f} found={r['good_n_found']} minp={r['min_born_prob']:.2e} ({time.time()-t0:.0f}s)", flush=True)
            json.dump({'results': results}, open(out, 'w'))
    summ = {'n_cases': len(results), 'n_success': sum(r['success'] for r in results),
            'min_born_prob': min(r['min_born_prob'] for r in results),
            'max_union_bad': max(r['union_bad_lattice'] for r in results),
            'max_single_ratio': max(r['max_mu_single_over_b5'] for r in results)}
    json.dump({'summary': summ, 'results': results}, open(out, 'w'), indent=1)
    print(json.dumps(summ, indent=1))
