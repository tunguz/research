#!/usr/bin/env python3
"""Independent decoding of the track's LM-best points (core_table.json 'z_best').

Own code (only the documented parameter layout is taken from the track): z = [Re V, Im V, a, b],
V rows = Alice vectors phi_{x,i} (compressed setting labels), closed-mode state
u = sin^2 a, v = sin^2 b, (s2, s3) = bilinear map of the quadrilateral P00=(1/2,1/2),
P10=(1-h,h), P11=(1,h), P01=(1,1), h = 1/(2m); G = diag(1, s2^2, s3^2).
Recomputes: squared residual (orthonormality + G-adjacency), state, least cross-setting ray
distance 1 - |<u,v>|^2 after Loewdin (polar) orthonormalisation computed via eigh, and the
same quantity without orthonormalisation (normalised raw vectors).
"""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CT = os.path.normpath(os.path.join(HERE, '../../../state/cores/core_table.json'))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def decode(z, P, m):
    z = np.asarray(z, float)
    nv = 3 * P
    assert len(z) == 6 * nv + 2, (len(z), P)
    V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
    a, b = z[6 * nv], z[6 * nv + 1]
    u, v = np.sin(a) ** 2, np.sin(b) ** 2
    h = 1.0 / (2 * m)
    P00, P10, P11, P01 = map(np.array, ([.5, .5], [1 - h, h], [1., h], [1., 1.]))
    s = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
    return V, float(s[0]), float(s[1])


def analyse(z, P, m, edges):
    V, s2, s3 = decode(z, P, m)
    g = np.array([1.0, s2 * s2, s3 * s3])
    res = 0.0
    for x in range(P):
        M = V[3 * x:3 * x + 3]
        Gm = M.conj() @ M.T - np.eye(3)        # Gm[i,j] = phi_i^* phi_j - delta
        for i in range(3):
            res += Gm[i, i].real ** 2
            for j in range(i + 1, 3):
                res += abs(Gm[i, j]) ** 2
    for (x, i), (y, j) in edges:
        res += abs(np.sum(V[3 * x + i].conj() * g * V[3 * y + j])) ** 2
    # Loewdin orthonormalisation per setting: columns phi_i -> M (M^* M)^(-1/2)
    U = []
    for x in range(P):
        M = V[3 * x:3 * x + 3].T
        w, Q = np.linalg.eigh(M.conj().T @ M)
        U.append(M @ (Q @ np.diag(w ** -0.5) @ Q.conj().T))
    dmin, draw, pair = 9.0, 9.0, None
    for x in range(P):
        for y in range(x + 1, P):
            for i in range(3):
                for j in range(3):
                    d = 1.0 - abs(np.vdot(U[x][:, i], U[y][:, j])) ** 2
                    if d < dmin:
                        dmin, pair = d, ((x, i), (y, j))
                    p, q = V[3 * x + i], V[3 * y + j]
                    dr = 1.0 - abs(np.vdot(p, q)) ** 2 / (np.vdot(p, p).real * np.vdot(q, q).real)
                    draw = min(draw, dr)
    edge_after = max([abs(np.sum(U[x][:, i].conj() * g * U[y][:, j])) for (x, i), (y, j) in edges] or [0])
    return {'residual2': res, 's2': s2, 's3': s3, 'dmin_polar': dmin, 'dmin_raw': draw, 'closest': pair,
            'max_edge_after_polar': float(edge_after), 'triangle_slack': s2 + s3 - 1, 'bound_slack': s3 - 1 / (2 * m)}


def main():
    rows = json.load(open(CT))['cores']
    out = {}
    for shape in ('4x11', '5x8'):
        rs = [r for r in rows if r['source'] == shape]
        per = {}
        for r in rs:
            ce, P = compress(r['edges'])
            assert P == r['settings_used']
            a = analyse(r['z_best'], P, r['m'], ce)
            a['track_residual2_LM'] = r['min_residual2_region_LM']
            a['track_dmin'] = r['min_ray_distance_across_settings']
            a['cert_distinct'] = r['exact_metric_power_certificate_distinct_rays']
            a['cert_coinc'] = r['exact_metric_power_certificate_coincident_allowed']
            a['realizable_in_region'] = r['realizable_in_region']
            a['min_residual2_over_region'] = r['min_residual2_over_region']
            per[r['index']] = a
        rel = [abs(a['residual2'] - a['track_residual2_LM']) / a['track_residual2_LM'] for a in per.values()]
        thr = {t: sum(a['dmin_polar'] < t for a in per.values()) for t in (1e-12, 1e-10, 1e-8, 1e-6, 1e-4)}
        thr_raw = {t: sum(a['dmin_raw'] < t for a in per.values()) for t in (1e-12, 1e-10, 1e-8, 1e-6, 1e-4)}
        co8 = sorted(k for k, a in per.items() if a['dmin_polar'] < 1e-8)
        between = sorted((k, f"{a['dmin_polar']:.1e}") for k, a in per.items() if 1e-10 <= a['dmin_polar'] < 1e-6)
        certd = sorted(k for k, a in per.items() if a['cert_distinct'])
        certc = sorted(k for k, a in per.items() if a['cert_coinc'])
        donly = [k for k in certd if k not in certc]
        print(f'## {shape}: {len(per)} cores; max relative diff of recomputed residual vs track: {max(rel):.2e}')
        print(f'   dmin_polar < threshold counts: {thr}')
        print(f'   dmin_raw   < threshold counts: {thr_raw}')
        print(f'   cores with dmin_polar < 1e-8: {len(co8)} {co8}')
        print(f'   cores with 1e-10 <= dmin < 1e-6 (threshold-sensitive): {between}')
        print(f'   realizable_in_region True: {[k for k, a in per.items() if a["realizable_in_region"]]}')
        print(f'   min recomputed residual2 among coincident-certified cores: '
              f'{min(per[k]["residual2"] for k in certc):.3e}; among distinct-certified: '
              f'{min(per[k]["residual2"] for k in certd):.3e}; min over-region (track, any method) certified: '
              f'{min(per[k]["min_residual2_over_region"] for k in certd):.3e}')
        print(f'   distinct-only certified cores {donly}: dmin_polar at LM-best = '
              f'{[(k, float("%.1e" % per[k]["dmin_polar"])) for k in donly]}')
        print(f'   coincident-certified cores dmin_polar: {[(k, float("%.1e" % per[k]["dmin_polar"])) for k in certc]}')
        print(f'   max |s3 - 1/2m| at LM-best: {max(abs(a["bound_slack"]) for a in per.values()):.2e}; '
              f'min triangle slack {min(a["triangle_slack"] for a in per.values()):.2e}')
        out[shape] = {'per_core': {str(k): {kk: (vv if not isinstance(vv, tuple) else str(vv)) for kk, vv in a.items()}
                                   for k, a in per.items()},
                      'counts_dmin_polar': {str(t): c for t, c in thr.items()},
                      'counts_dmin_raw': {str(t): c for t, c in thr_raw.items()},
                      'cores_dmin_lt_1e-8': co8}
    json.dump(out, open(os.path.join(HERE, 'decode_minimizers.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
