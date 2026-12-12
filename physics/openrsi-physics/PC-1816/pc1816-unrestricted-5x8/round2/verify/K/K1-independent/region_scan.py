"""Independent numerical scan of the region {(i) s1<s2+s3, T5} (s1=1 normalization).

Checks: (a) the infimum of s3/s1 is 2/(4k-1) (grid over Delta=s1-s2 for each s3);
(b) the minimum of g3 at Tr G = 1 (g_i = s_i^2) over the region, vs the vertex value;
(c) T5 + (i) imply T1..T4 and T6 on a dense random sample (implications claimed as corollaries).
"""
import os, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def T5(s1, s2, s3, k):
    return s1 * (2 * s1 + s3) < k * (s1 - s2 + s3) * (s1 + s2 + s3)


def cond_i(s1, s2, s3):
    return s1 < s2 + s3


out = {}
rng = np.random.default_rng(7)
for shape, k, m in [('5x8', 5, 13), ('6x7', 6, 13), ('4x11', 4, 15), ('4x10', 4, 14)]:
    # (a)+(b): dense grid in (Delta, s3) with s1=1, s2=1-Delta, 0<=s3<=s2
    N = 4001
    D = np.linspace(0, 0.5, N)
    Y = np.linspace(0, 0.5, N)
    DD, YY = np.meshgrid(D, Y, indexing='ij')
    s1, s2, s3 = np.ones_like(DD), 1 - DD, YY
    ok = cond_i(s1, s2, s3) & T5(s1, s2, s3, k) & (s3 <= s2)
    ymin = float(YY[ok].min())
    g = np.stack([s1 ** 2, s2 ** 2, s3 ** 2])
    g3n = g[2] / g.sum(0)
    i = np.argmin(np.where(ok, g3n, np.inf))
    # refine: for each Delta on a fine grid solve T5 boundary in s3 by bisection, keep (i)
    best = (np.inf, None)
    for dl in np.linspace(0, 0.5, 20001):
        lo, hi = 0.0, 1 - dl
        f = lambda y: k * (dl + y) * (2 - dl + y) - (2 + y)
        if f(hi) <= 0:
            continue
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if f(mid) > 0:
                hi = mid
            else:
                lo = mid
        y = max(hi, dl)       # (i) needs y > dl
        if y > 1 - dl:
            continue
        val = y ** 2 / (1 + (1 - dl) ** 2 + y ** 2)
        if val < best[0]:
            best = (val, (dl, y))
    r = 2 / (4 * k - 1)
    vert = r ** 2 / (1 + (1 - r) ** 2 + r ** 2)
    out[shape] = {'k': k, 'grid_min_s3_over_s1': ymin, 'claimed_inf': r,
                  'grid_min_g3_TrG1': float(g3n.flat[i]), 'grid_argmin_Delta_s3': [float(DD.flat[i]), float(YY.flat[i])],
                  'boundary_min_g3_TrG1': best[0], 'boundary_argmin_Delta_s3': best[1], 'vertex_g3_TrG1': vert}
    # (c) implications on random samples inside (i)+T5
    S = rng.uniform(0, 1, size=(400000, 2))
    s2r = np.maximum(S[:, 0], S[:, 1]); s3r = np.minimum(S[:, 0], S[:, 1]); s1r = np.ones_like(s2r)
    sel = cond_i(s1r, s2r, s3r) & T5(s1r, s2r, s3r, k)
    a, b, c = s1r[sel], s2r[sel], s3r[sel]
    Tt = a + b + c
    imp = {'T1 s1<m s3': bool(np.all(a < m * c)), 'T2 s1<2k s3': bool(np.all(a < 2 * k * c)),
           'T3 2s1<m(D+s3)': bool(np.all(2 * a < m * (a - b + c))), 'T4 s1<k(D+s3)': bool(np.all(a < k * (a - b + c))),
           'T6': bool(np.all(a * (2 * a + c) < 2 * k * c * Tt)), 'n_samples_in_region': int(sel.sum()),
           'min_s3_over_s1_sampled': float(c.min())}
    out[shape]['implications_sampled'] = imp
    print(shape, json.dumps(out[shape]))

json.dump(out, open(os.path.join(HERE, 'results', 'region_scan.json'), 'w'), indent=1)
