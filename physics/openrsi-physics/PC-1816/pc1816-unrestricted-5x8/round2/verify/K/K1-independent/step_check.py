"""Step-by-step numerical check of the T5 per-input proof chain on many frames (numerical).

For each frame (random rank-one POVMs with K outcomes, and the adversarial frames found by
adv_search.py) and spectrum, on a Fibonacci lattice of N points:
  (S1) max_i r_i(n) >= a(n) everywhere (averaging step);
  (S2) on the bad set B: sum_i p_i d_i(n) <= 2 s3 - 2 Delta n_z, d_i >= 0  (budget);
  (S3) sum_i p_i kappa_i >= S - Delta (s3 - Delta)/T  (kappa step);
  (S4) int_B sum p_i d_i >= (sum p_i kappa_i) A^2/(4 pi)  (bathtub on the slacks);
  (S5) int_B n_z >= A^2/(4 pi) - A  (bathtub on n_z);
  (S6) mu(B) <= b5.
Here d_i is computed from the definition d_i = tau_i(n) - n.h_i with tau_i = 2 theta (1+t_i) - 1,
theta = 1 - a(n), independently of the g_i rewrite in badset.py.
"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import b5, random_isometry, frame_vectors, fib_sphere, r_values, constraints, measure_meridian

pts = fib_sphere(300000)
w_pt = 4 * np.pi / len(pts)
rng = np.random.default_rng(11)


def check(V, s):
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    a = (S + Dl * pts[:, 2]) / (2 * T)
    r = r_values(V, pts)
    out = {}
    out['S1_min_maxr_minus_a'] = float((r.max(axis=1) - a).min())
    bad = np.all(r <= (1 - a)[:, None], axis=1)
    Avol = bad.sum() * w_pt
    p = np.sum(np.abs(V[:, :2]) ** 2, axis=1)
    q = np.abs(V[:, 2]) ** 2
    keep = p > 1e-14
    p, q, W = p[keep], q[keep], V[keep, :2]
    z = np.conj(W[:, 0]) * W[:, 1]
    h = np.stack([2 * z.real, 2 * z.imag, np.abs(W[:, 0]) ** 2 - np.abs(W[:, 1]) ** 2], axis=1) / p[:, None]
    t = q / p
    theta = 1 - a
    tau = 2 * theta[:, None] * (1 + t[None, :]) - 1
    d = tau - pts @ h.T                      # (N,K)
    nb = pts[bad]
    if bad.any():
        out['S2_min_d_on_B'] = float(d[bad].min())
        out['S2_max_budget_violation'] = float((d[bad] @ p - (2 * s3 - 2 * Dl * nb[:, 2])).max())
    beta = Dl * (1 + t) / T
    kap = np.linalg.norm(h + beta[:, None] * np.array([0, 0, 1.0])[None, :], axis=1)
    Pk = float(np.sum(p * kap))
    out['S3_margin'] = Pk - (S - Dl * (s3 - Dl) / T)
    lhs4 = float((d[bad] @ p).sum() * w_pt) if bad.any() else 0.0
    out['S4_margin'] = lhs4 - Pk * Avol ** 2 / (4 * np.pi)
    out['S5_margin'] = float(nb[:, 2].sum() * w_pt) - (Avol ** 2 / (4 * np.pi) - Avol) if bad.any() else 0.0
    G, C = constraints(V, s)
    mu = measure_meridian(G, C, 8000)
    out['mu_meridian'] = mu
    out['mu_lattice'] = Avol / (4 * np.pi)
    out['S6_ratio'] = mu / b5(s)
    return out


if __name__ == '__main__':
    rows = []
    spectra = [(1, 1, 0.1), (1, 0.9, 0.15), (1, 17 / 19, 2 / 19), (1, 0.7, 0.4), (1, 0.5, 0.3), (1, 0.98, 0.05), (1, 0.6, 0.6)]
    for s in spectra:
        for K in [3, 3, 4, 5, 6, 8]:
            for rep in range(6):
                V = frame_vectors(random_isometry(K, rng), s)
                rows.append({'s': list(s), 'K': K, 'kind': 'random', **check(V, s)})
    adv = os.path.join(HERE, 'results', 'adv_search.json')
    if os.path.exists(adv):
        for r in json.load(open(adv))['results']:
            V = np.array(r['frame_real']) + 1j * np.array(r['frame_imag'])
            rows.append({'s': r['s'], 'K': r['K'], 'kind': 'adversarial:' + r['spectrum'], **check(V, tuple(r['s']))})
    tol = 4 * np.pi / len(pts) * 50   # lattice discretization tolerance scale
    summ = {
        'n_frames': len(rows),
        'S1_min': min(x['S1_min_maxr_minus_a'] for x in rows),
        'S2_min_d_on_B': min(x.get('S2_min_d_on_B', 0) for x in rows),
        'S2_max_budget_violation': max(x.get('S2_max_budget_violation', -1) for x in rows),
        'S3_min_margin': min(x['S3_margin'] for x in rows),
        'S4_min_margin': min(x['S4_margin'] for x in rows),
        'S5_min_margin': min(x['S5_margin'] for x in rows),
        'S6_max_ratio_meridian': max(x['S6_ratio'] for x in rows),
        'n_nonempty_bad': sum(1 for x in rows if x['mu_meridian'] > 0),
        'lattice_N': len(pts),
    }
    json.dump({'summary': summ, 'rows': rows}, open(os.path.join(HERE, 'results', 'step_check.json'), 'w'), indent=1)
    print(json.dumps(summ, indent=1))
