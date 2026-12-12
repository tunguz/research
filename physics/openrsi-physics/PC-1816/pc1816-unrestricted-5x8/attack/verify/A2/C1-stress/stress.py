#!/usr/bin/env python3
"""Adversarial stress test of claim C1 (no archived core realizable in the admissible region).

Uses region_real.py (imported read-only from attack/state/cores) for the residual system.
Parts (all tasks in one Pool(2), results checkpointed to stress_results.json):
  A  continuation scans in s2 along the closed 2m edge s3 = 1/(2m) for the lowest cores
     (warm start from the best stored point; LM over Alice's bases only at each fixed state),
     looking for a dip of the fixed-state minimum towards 0.
  B  fresh random starts with a DIFFERENT start distribution than the track (state started ON
     the 2m edge or near G = I, longer LM budget), on the cores with the smallest minima.
  C  positive controls: (i) planted graphs (12 edges, 5 settings) realized by construction at a
     state on the 2m edge; (ii) core 43 (5x8) with one edge deleted.  The track's own test()
     routine (fewer starts) must find interior realizations for (i).
"""
import json, os, sys, time
from multiprocessing import Pool
import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
CORES = os.path.join(ROOT, 'attack/state/cores')
sys.path.insert(0, CORES)
import region_real as RR  # noqa: E402

OUT = os.path.join(HERE, 'stress_results.json')


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class Fixed:
    def __init__(self, g):
        self.g = np.asarray(g, float)
        self.mode = 'closed'

    def state(self, t):
        return self.g, np.zeros((2, 3))


def fixed_lm(pb, V0, s2, s3, nfev):
    pb.region = Fixed([1.0, s2 * s2, s3 * s3])
    nv = pb.nvec
    t = np.zeros(2)
    f = lambda y: pb.fun(np.concatenate([y, t]))
    j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
    r = least_squares(f, V0, jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return float(np.sum(f(r.x)[:pb.mcore] ** 2)), r.x


def task_A(args):
    tag, P, ce, m, z, grid, nfev = args
    pb = RR.Problem(P, ce, m, 'closed')
    nv = pb.nvec
    s3 = 1.0 / (2 * m)
    z = np.asarray(z, float)
    s_best = pb.state_info(z)['amplitudes_s1_1']
    out = []
    # two directions from the best s2
    for direction in (+1, -1):
        V = z[:6 * nv].copy()
        pts = [g for g in grid if (g - s_best[1]) * direction >= 0]
        pts = sorted(pts, key=lambda g: abs(g - s_best[1]))
        for s2 in pts:
            pbf = RR.Problem(P, ce, m, 'closed')
            c, V = fixed_lm(pbf, V, s2, s3, nfev)
            out.append((float(s2), c))
    out.sort()
    return ('A', tag, {'s3': s3, 's_best': s_best, 'scan': out})


def task_B(args):
    tag, P, ce, m, seed, kind, nfev = args
    rng = np.random.default_rng(seed)
    pb = RR.Problem(P, ce, m, 'closed')
    if kind == 'edge':          # state started on the 2m edge (u = 1), v uniform
        t = np.array([np.pi / 2 + 0.02 * rng.normal(), np.arcsin(np.sqrt(rng.uniform()))])
    elif kind == 'GI':          # near the maximally entangled corner P01 (u = 0, v = 1)
        t = np.array([0.05 * rng.normal(), np.pi / 2 + 0.05 * rng.normal()])
    else:                       # g1 = g2 edge (v = 1), u uniform
        t = np.array([np.arcsin(np.sqrt(rng.uniform())), np.pi / 2 + 0.02 * rng.normal()])
    z0 = pb.start(rng, t)
    try:
        c, z, nf = pb.solve(max_nfev=nfev, z0=z0)
    except Exception:
        return ('B', tag, {'seed': seed, 'kind': kind, 'cost': float('inf')})
    inf = pb.state_info(z)
    return ('B', tag, {'seed': seed, 'kind': kind, 'cost': c, 's': inf['amplitudes_s1_1'],
                       'interior': bool(RR.interior(inf)), 'z': z.tolist() if c < 1e-15 else None})


def planted(seed, s2, s3, P=5):
    """Random 12-edge graph on 5 settings realized by construction at G = diag(1, s2^2, s3^2)."""
    rng = np.random.default_rng(seed)
    g = np.array([1.0, s2 * s2, s3 * s3])
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    vecs = {(0, i): Q[:, i] for i in range(3)}
    edges = []
    for x in range(1, P):
        prev = [k for k in vecs if k[0] < x]
        a, b = [prev[i] for i in rng.choice(len(prev), 2, replace=False)]
        p0 = np.conj(np.cross(g * vecs[a], g * vecs[b]))
        p0 /= np.linalg.norm(p0)
        c = prev[rng.choice(len(prev))]
        while c in (a, b):
            c = prev[rng.choice(len(prev))]
        p1 = np.conj(np.cross(g * vecs[c], p0))
        p1 /= np.linalg.norm(p1)
        p2 = np.conj(np.cross(p0, p1))
        p2 /= np.linalg.norm(p2)
        perm = rng.permutation(3)
        for idx, p in zip(perm, (p0, p1, p2)):
            vecs[(x, int(idx))] = p
        i0, i1 = int(perm[0]), int(perm[1])
        edges += [(a, (x, i0)), (b, (x, i0)), (c, (x, i1))]
    # verify construction
    err = max(abs(np.vdot(vecs[u], g * vecs[v])) for u, v in edges)
    return [(tuple(map(int, u)), tuple(map(int, v))) for u, v in edges], err


def task_C(args):
    tag, P, ce, m, starts, seed0 = args
    edges = [tuple(map(tuple, e)) for e in ce]
    pb = RR.Problem(P, edges, m, 'closed')
    best = (np.inf, None)
    nstart = 0
    for k in range(starts):
        c, z, nf, _ = RR.one_start((P, edges, m, 'closed', seed0 + k, 1200))
        nstart += 1
        if c < best[0]:
            best = (c, z)
        if c < RR.TOL and RR.interior(pb.state_info(z)):
            break
    c, z = best
    ok = bool(c < RR.TOL and z is not None and RR.interior(pb.state_info(z)))
    s = pb.state_info(z)['amplitudes_s1_1'] if z is not None else None
    return ('C', tag, {'found_interior_realization': ok, 'best': c, 'starts_used': nstart, 's': s})


def main():
    T = json.load(open(os.path.join(CORES, 'core_table.json')))['cores']
    ext = json.load(open(os.path.join(CORES, 'results/B8_extra_table.json')))
    get = lambda src, k: [c for c in T if c['source'] == src and c['index'] == k][0]
    tasks = []
    # ---- A: continuation scans along the 2m edge
    for src, k in (('5x8', 43), ('5x8', 100), ('5x8', 131)):
        c = get(src, k)
        ce, P = compress([tuple(map(tuple, e)) for e in c['edges']])
        z = ext[str(k)]['z_best'] if (src == '5x8' and str(k) in ext) else c['z_best']
        m = c['m']
        lo = 1 - 1 / (2 * m)
        grid = sorted(set(np.round(np.concatenate([np.linspace(lo, 1.0, 25), np.linspace(0.995, 1.0, 21)]), 8)))
        tasks.append(('A', (f'{src}:{k}', P, ce, m, z, [float(x) for x in grid], 6000)))
    # ---- C: planted positive controls (state on the 2m edge of m = 13) and core 43 minus an edge
    for sd in range(8):
        s2 = [0.97, 0.99, 0.999, 1.0][sd % 4]
        e, err = planted(1000 + sd, s2, 1 / 26)
        assert err < 1e-12, err
        tasks.append(('C', (f'planted{sd}:s2={s2}', 5, e, 13, 64, 50000 + 100 * sd)))
    c43 = get('5x8', 43)
    ce43, P43 = compress([tuple(map(tuple, e)) for e in c43['edges']])
    for d in range(len(ce43)):
        tasks.append(('C', (f'core43-minus-{d}', P43, [e for i, e in enumerate(ce43) if i != d], 13, 64, 70000 + 100 * d)))
    # ---- B: fresh starts, different distribution
    targets = [('5x8', 43), ('5x8', 100), ('5x8', 131), ('5x8', 127), ('5x8', 125), ('5x8', 114),
               ('4x11', 1), ('4x11', 15), ('4x11', 19), ('4x11', 22)]
    for src, k in targets:
        c = get(src, k)
        ce, P = compress([tuple(map(tuple, e)) for e in c['edges']])
        for s in range(100):
            kind = ('edge', 'edge', 'GI', 'g12')[s % 4]
            tasks.append(('B', (f'{src}:{k}', P, ce, c['m'], 9_000_000 + 1000 * k + s + (0 if src == '5x8' else 500), kind, 2500)))
    res = {'A': {}, 'B': {}, 'C': {}}
    t0 = time.time()
    fn = {'A': task_A, 'B': task_B, 'C': task_C}

    def run(item):
        kind, args = item
        return fn[kind](args)

    with Pool(2) as pool:
        for n, (kind, tag, r) in enumerate(pool.imap_unordered(_dispatch, tasks, chunksize=1)):
            if kind == 'B':
                res['B'].setdefault(tag, []).append(r)
            else:
                res[kind][tag] = r
            if kind != 'B' or n % 20 == 0:
                json.dump(res, open(OUT, 'w'))
                print(f'[{time.time()-t0:6.0f}s] {n+1}/{len(tasks)} {kind} {tag} '
                      f'{(r.get("best") if kind=="C" else (min(x[1] for x in r["scan"]) if kind=="A" else r["cost"]))}',
                      flush=True)
    json.dump(res, open(OUT, 'w'))
    print('done', time.time() - t0, flush=True)


def _dispatch(item):
    kind, args = item
    return {'A': task_A, 'B': task_B, 'C': task_C}[kind](args)


if __name__ == '__main__':
    main()
