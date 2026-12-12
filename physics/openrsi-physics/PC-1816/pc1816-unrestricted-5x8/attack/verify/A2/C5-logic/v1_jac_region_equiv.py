#!/usr/bin/env python3
"""C5 audit, part 1 (single process): Jacobian, region map, equivalence with real3.

Imports region_real.py and nonmax/real3.py read-only.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '../../../..'))          # .../pc1816-unrestricted-5x8
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import region_real as RR  # noqa: E402
import real3  # noqa: E402

OUT = {}


def fd_jac(pb, z, h=1e-7):
    Jn = np.zeros((pb.mpad, len(z)))
    for k in range(len(z)):
        e = np.zeros_like(z)
        e[k] = h
        Jn[:, k] = (pb.fun(z + e) - pb.fun(z - e)) / (2 * h)
    return Jn


def jac_checks():
    st = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json')))
    rng = np.random.default_rng(12345)
    res = []
    cores = [st['cores'][k] for k in (0, 7, 50, 136)]
    for ci, core in enumerate(cores):
        C = [tuple(map(tuple, e)) for e in core]
        for mode in ('closed', 'open'):
            for extra in ({}, dict(lines=[0, 0], line_alice=[((0, 1), 0), ((2, 0), 1), ((4, 2), 1)],
                                   line_line=[(0, 1)])):
                pb = RR.Problem(5, C, 13, mode, **extra)
                for where in ('random', 'a=pi/2 (2m edge)', 'a=0 (g2=g3)', 'b=0', 'b large/small'):
                    z = pb.start(rng)
                    nv = pb.nvec
                    if where.startswith('a=pi/2'):
                        z[6 * nv] = np.pi / 2
                    elif where.startswith('a=0'):
                        z[6 * nv] = 0.0
                    elif where == 'b=0':
                        z[6 * nv + 1] = 0.0
                    elif where.startswith('b large'):
                        z[6 * nv + 1] = 3.0 if mode == 'open' else 1e-3
                    J = pb.jac(z)
                    Jn = fd_jac(pb, z)
                    err = float(np.max(np.abs(J - Jn)))
                    res.append(dict(core=ci, mode=mode, lines=bool(extra), where=where, maxerr=err,
                                    jmax=float(np.max(np.abs(J)))))
    worst = max(r['maxerr'] for r in res)
    print(f'[jac] {len(res)} FD comparisons, worst max|J-J_fd| = {worst:.2e}')
    OUT['jac'] = dict(n=len(res), worst=worst, rows=res)


def region_checks():
    out = {}
    for m in (2, 3, 13, 15, 100):
        R = RR.Region(m, 'closed')
        P00, P10, P11, P01 = R.P00, R.P10, R.P11, R.P01
        h = 1 / (2 * m)
        corners_ok = (np.allclose(P00, [.5, .5]) and np.allclose(P10, [1 - h, h]) and np.allclose(P11, [1, h])
                      and np.allclose(P01, [1, 1]))
        # Jacobian determinant of the bilinear map is affine in (u,v): check its sign at the 4 corners
        dets = []
        for (u, v) in [(0, 0), (1, 0), (1, 1), (0, 1)]:
            _, su, sv = R.amplitudes(u, v)
            dets.append(float(su[0] * sv[1] - su[1] * sv[0]))
        # 'into': random parameters land in the closed region
        rng = np.random.default_rng(m)
        bad_into = 0
        for mode in ('closed', 'open'):
            Rm = RR.Region(m, mode)
            for _ in range(20000):
                t = Rm.random_t(rng) + rng.normal(scale=5.0, size=2) * (mode == 'closed')   # any real t
                u, v, _, _ = Rm.uv(t)
                s, _, _ = Rm.amplitudes(u, v)
                s2, s3 = s
                if not (1 >= s2 - 1e-15 and s2 >= s3 - 1e-15 and 1 <= s2 + s3 + 1e-15 and 1 <= 2 * m * s3 + 1e-12):
                    bad_into += 1
                if mode == 'open' and not (s2 + s3 - 1 > 0):
                    bad_into += 1                     # open mode must never touch the triangle edge
        # 'onto': random points of the region are hit (Newton inverse of the bilinear map)
        bad_onto, maxres = 0, 0.0
        npts = 0
        while npts < 5000:
            s2, s3 = rng.uniform(0.5, 1.0), rng.uniform(h, 1.0)
            if not (s3 <= s2 and s2 + s3 > 1):
                continue
            npts += 1
            uv = np.array([0.5, 0.5])
            for _ in range(60):
                s, su, sv = R.amplitudes(*uv)
                F = s - np.array([s2, s3])
                Jm = np.column_stack([su, sv])
                uv = uv - np.linalg.solve(Jm, F)
            s, _, _ = R.amplitudes(*uv)
            r = float(np.max(np.abs(s - [s2, s3])))
            maxres = max(maxres, r)
            if r > 1e-12 or uv.min() < -1e-12 or uv.max() > 1 + 1e-12:
                bad_onto += 1
            # and the parametrization reaches it: params -> uv -> same point (closed mode)
            t = R.params(*np.clip(uv, 0, 1))
            u2, v2, _, _ = R.uv(t)
            s_b, _, _ = R.amplitudes(u2, v2)
            if np.max(np.abs(s_b - [s2, s3])) > 1e-9:
                bad_onto += 1
        out[m] = dict(corners_ok=bool(corners_ok), jacdet_corners=dets, bad_into=bad_into, onto_points=npts,
                      bad_onto=bad_onto, onto_maxres=maxres)
        print(f'[region m={m}] corners_ok={corners_ok} det(corners)={np.round(dets, 5)} bad_into={bad_into} '
              f'bad_onto={bad_onto}/{npts} (Newton res {maxres:.1e})')
    # edge identification
    R = RR.Region(13, 'closed')
    edges = {}
    for name, f in [('v=0', lambda x: (x, 0)), ('u=1', lambda x: (1, x)), ('v=1', lambda x: (x, 1)),
                    ('u=0', lambda x: (0, x))]:
        pts = [R.amplitudes(*f(x))[0] for x in np.linspace(0, 1, 11)]
        edges[name] = dict(max_tri=float(max(abs(p[0] + p[1] - 1) for p in pts)),
                       max_2m=float(max(abs(p[1] - 1 / 26) for p in pts)),
                       max_s2eq1=float(max(abs(p[0] - 1) for p in pts)),
                       max_s2eqs3=float(max(abs(p[0] - p[1]) for p in pts)))
    print('[region edges m=13]', json.dumps(edges))
    out['edges_m13'] = edges
    # open mode: inf over b of triangle slack at fixed u, and what b gives slack 1e-8
    Ro = RR.Region(13, 'open')
    slack = []
    for b in (1.0, 2.0, 3.0, 4.0, 4.5, 5.0, 6.0, 10.0):
        u, v, _, _ = Ro.uv(np.array([np.pi / 4, b]))
        s, _, _ = Ro.amplitudes(u, v)
        slack.append((b, float(s[0] + s[1] - 1)))
    print('[open mode] triangle slack vs b at u=1/2:', [(b, f'{x:.2e}') for b, x in slack])
    out['open_slack_vs_b'] = slack
    OUT['region'] = out


def equivalence_with_real3():
    """Same unknown vectors, state g matched: residual vectors of real3 and region_real coincide."""
    st = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json')))
    rng = np.random.default_rng(7)
    worst_f, worst_jv = 0.0, 0.0
    n = 0
    for core in st['cores'][:20]:
        C = [tuple(map(tuple, e)) for e in core]
        for extra in ({}, dict(lines=[0], line_alice=[((1, 2), 0), ((3, 0), 0)], line_line=[])):
            pr = RR.Problem(5, C, 13, 'closed', **extra)
            p3 = real3.Problem(5, C, **extra)
            assert pr.mpad == p3.mpad and pr.n == p3.n, (pr.mpad, p3.mpad, pr.n, p3.n)
            z = pr.start(rng)
            # pick a region state with ln g in (-5, 0] so real3 can represent it
            nv = pr.nvec
            while True:
                t = pr.region.random_t(rng)
                g, _ = pr.region.state(t)
                if np.all(np.log(g[1:]) > -4.9):
                    break
            z[6 * nv:6 * nv + 2] = t
            z3 = z.copy()
            z3[6 * nv:6 * nv + 2] = np.arctanh(np.log(g[1:]) / real3.SMAX)
            V3, g3, _ = p3.split(z3)
            assert np.allclose(g3, g, rtol=1e-12)
            f1, f3 = pr.fun(z), p3.fun(z3)
            worst_f = max(worst_f, float(np.max(np.abs(f1 - f3))))
            J1, J3 = pr.jac(z), p3.jac(z3)
            worst_jv = max(worst_jv, float(np.max(np.abs(J1[:, :6 * nv] - J3[:, :6 * nv]))))
            n += 1
    print(f'[equiv real3] {n} cases: max|f_region - f_real3| = {worst_f:.2e}; '
          f'max|J_region - J_real3| on vector columns = {worst_jv:.2e}')
    OUT['equiv_real3'] = dict(cases=n, max_fun_diff=worst_f, max_jac_vec_diff=worst_jv)


if __name__ == '__main__':
    jac_checks()
    region_checks()
    equivalence_with_real3()
    json.dump(OUT, open(os.path.join(HERE, 'v1_results.json'), 'w'), indent=1, default=float)
