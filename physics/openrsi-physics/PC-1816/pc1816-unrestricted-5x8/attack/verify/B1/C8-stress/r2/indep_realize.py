#!/usr/bin/env python3
"""C8 stress (run 2): independent numerical falsification attempt for exactly certified edge sets.

Independent of nonmax/real3.py and of the earlier C8-stress realize.py: every ray is a free
complex 3-vector; within a setting the rays present must be mutually orthogonal (standard
inner product: Alice's measurement basis), across settings an edge (u,v) means
phi_u^dagger G phi_v = 0.  All residuals are normalised cosines (scale invariant):
  edge:    phi_u^H G phi_v / sqrt(phi_u^H G phi_u * phi_v^H G phi_v)
  within:  phi_i^H phi_j  / (|phi_i| |phi_j|)
G = diag(1, e^l2, e^l3) with l2, l3 in [-ln C, 0]  (WLOG largest Schmidt weight 1, so
cond(G) = s1^2/s3^2 <= C).  C = 676 is Astra's bound (s1 <= 2 m s3, m = 13) for 5x8.
A certified set is refuted only if some start reaches residual ~1e-12 with cond(G) <= C.
Positive controls: one-edge-deleted subgraphs (expected realizable).

usage: indep_realize.py OUT_JSON SHARD NSHARDS [--starts 12]
"""
import json
import math
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CERT = os.path.join(ROOT, 'attack', 'exact', 'certify')


def load_jobs():
    jobs = []
    x5 = json.load(open(os.path.join(CERT, 'exact_cegar_X5_state.json')))['cores']
    for k, C in enumerate(x5):
        jobs.append((f'X5[{k}]', C))
    p5 = json.load(open(os.path.join(ROOT, 'nonmax', 'results', 'cegar_B8_state.json')))['cores']
    for k in (4, 33, 132, 135, 136):  # the five certified only under the distinct-ray assumption
        jobs.append((f'P5[{k}]', p5[k]))
    x4 = json.load(open(os.path.join(CERT, 'exact_cegar_X4_state.json')))['cores']
    for k, C in enumerate(x4):
        jobs.append((f'X4[{k}]', C))
    # positive controls: delete one edge from a few certified sets (should become realizable)
    for k in (0, 6, 17, 30, 40, 48):
        C = x5[k]
        jobs.append((f'CTRL X5[{k}]-e0', C[1:]))
    return jobs


def make_problem(C):
    verts = sorted({tuple(u) for e in C for u in e})
    idx = {v: i for i, v in enumerate(verts)}
    E = [(idx[tuple(u)], idx[tuple(v)]) for u, v in C]
    for a, b in E:
        assert verts[a][0] != verts[b][0], 'same-setting edge in core'
    W = []
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if verts[i][0] == verts[j][0]:
                W.append((i, j))
    Ea = np.array([e[0] for e in E]); Eb = np.array([e[1] for e in E])
    Wa = np.array([w[0] for w in W], dtype=int); Wb = np.array([w[1] for w in W], dtype=int)
    n = len(verts)
    return verts, Ea, Eb, Wa, Wb, n


def unpack(z, n):
    Z = z[:6 * n].reshape(n, 6)
    phi = Z[:, :3] + 1j * Z[:, 3:]
    g = np.array([1.0, math.exp(z[6 * n]), math.exp(z[6 * n + 1])])
    return phi, g


def resid(z, prob):
    verts, Ea, Eb, Wa, Wb, n = prob
    phi, g = unpack(z, n)
    Gphi = phi * g
    nG = np.sqrt(np.real(np.sum(np.conj(phi) * Gphi, axis=1)))
    nS = np.sqrt(np.real(np.sum(np.conj(phi) * phi, axis=1)))
    re = np.sum(np.conj(phi[Ea]) * Gphi[Eb], axis=1) / (nG[Ea] * nG[Eb])
    out = [re.real, re.imag]
    if len(Wa):
        rw = np.sum(np.conj(phi[Wa]) * phi[Wb], axis=1) / (nS[Wa] * nS[Wb])
        out += [rw.real, rw.imag]
    return np.concatenate(out)


def random_start(prob, rng, lnC):
    verts, Ea, Eb, Wa, Wb, n = prob
    z = np.zeros(6 * n + 2)
    settings = sorted({v[0] for v in verts})
    for x in settings:
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        Q, _ = np.linalg.qr(A)
        for i, v in enumerate(verts):
            if v[0] == x:
                col = Q[:, v[1]]
                z[6 * i:6 * i + 3] = col.real
                z[6 * i + 3:6 * i + 6] = col.imag
    z[6 * n] = -lnC * rng.random()
    z[6 * n + 1] = -lnC * rng.random()
    return z


def min_raysep(z, prob):
    verts, Ea, Eb, Wa, Wb, n = prob
    phi, g = unpack(z, n)
    phin = phi / np.linalg.norm(phi, axis=1)[:, None]
    best = 2.0
    for i in range(n):
        for j in range(i + 1, n):
            if verts[i][0] != verts[j][0]:
                best = min(best, 1 - abs(np.vdot(phin[i], phin[j])))
    return best


def run_job(name, C, Cs, starts, seed):
    if isinstance(starts, int):
        starts = {Cb: starts for Cb in Cs}
    prob = make_problem(C)
    n = prob[5]
    res = {'name': name, 'edges': len(C), 'settings': len({u[0] for e in C for u in e}), 'by_C': {}}
    for Cb in Cs:
        lnC = math.log(Cb)
        rng = np.random.default_rng(seed)
        lo = np.full(6 * n + 2, -np.inf); hi = np.full(6 * n + 2, np.inf)
        lo[6 * n:] = -lnC; hi[6 * n:] = 0.0
        best = None
        t0 = time.time()
        for s in range(starts[Cb]):
            z0 = random_start(prob, rng, lnC)
            z0 = np.clip(z0, lo + 1e-12, hi - 1e-12)
            try:
                sol = least_squares(resid, z0, args=(prob,), bounds=(lo, hi), method='trf',
                                    xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=2000)
            except Exception as ex:  # noqa
                continue
            r = float(np.linalg.norm(sol.fun))
            if best is None or r < best[0]:
                best = (r, sol.x.copy())
            if r < 1e-13:
                break
        r, zb = best
        phi, g = unpack(zb, n)
        res['by_C'][str(Cb)] = {'best_resid': r, 'max_abs': float(np.max(np.abs(resid(zb, prob)))),
                                'cond_G': float(1.0 / min(g)), 'g': [float(t) for t in g],
                                'min_cross_raysep': float(min_raysep(zb, prob)), 'starts': starts[Cb],
                                'secs': round(time.time() - t0, 2)}
    return res


def main():
    out, shard, nsh = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    Cs = [676.0, math.exp(10.0)]
    starts = {676.0: 6, math.exp(10.0): 3}
    jobs = load_jobs()
    mine = [j for k, j in enumerate(jobs) if k % nsh == shard]
    results = []
    for k, (name, C) in enumerate(mine):
        r = run_job(name, C, Cs, starts, seed=1000 + k)
        results.append(r)
        line = f'{name:>16} E={r["edges"]:2d} ' + ' | '.join(
            f'C={float(c):.0f}: resid={v["best_resid"]:.3e} cond={v["cond_G"]:.3g} raysep={v["min_cross_raysep"]:.2e}'
            for c, v in r['by_C'].items())
        print(line, flush=True)
        with open(out, 'w') as f:
            json.dump(results, f, indent=1)


if __name__ == '__main__':
    main()
