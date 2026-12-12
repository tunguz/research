#!/usr/bin/env python3
"""Adversarial stress test of claim C3 (track A3): distinct-ray exact cores become realizable
in the m = 13 region once rays from different settings coincide.

Single process (no pool), so two shards can run side by side under a 2-process cap.

For every selected core of results/state.json:
  1. region test exactly as cegar5x8.Tester.test (closed mode, m = 13, same seeds as
     sanity_exact.py: seed0 = 91000 + 1000*k, early exit at the first interior sub-TOL start,
     polish best 2, interior_retry for sub-TOL points on the triangle edge), run sequentially;
  2. independent re-verification of the returned point (own code: own region map, polar
     re-orthonormalization, edge residuals with G, slack, coincident ray pairs);
  3. optional shrunk-region tests: the state is restricted to s2 + s3 - s1 >= delta (s1 = 1),
     i.e. the triangle edge is moved inside by delta.  A sub-TOL point there is a realization
     whose triangle slack is at least delta (rules out near-edge artifacts at slack ~1e-8).

Usage:
  python -B stress_c3.py --sel sample28 --deltas 1e-4,1e-3,1e-2 --out sample28.json
  python -B stress_c3.py --sel coinc_true --out negctl.json
  python -B stress_c3.py --sel rest --shard 0/1 --out rest.json
"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS',
           'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(1, os.path.join(ROOT, 'nonmax'))
import numpy as np  # noqa: E402
import region_real as RR  # noqa: E402
import cegar as CG  # noqa: E402

STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')
M = 13


# ---------------------------------------------------------------------------------------
class ShrunkRegion(RR.Region):
    """Admissible region with the strict triangle edge moved inside: s2 + s3 >= 1 + delta."""

    def __init__(self, m, delta, mode='closed'):
        super().__init__(m, mode)
        h = 1.0 / (2.0 * m)
        assert 0 <= delta < h
        self.delta = delta
        self.P00 = np.array([(1 + delta) / 2, (1 + delta) / 2])
        self.P10 = np.array([1 + delta - h, h])
        self.P11 = np.array([1.0, h])
        self.P01 = np.array([1.0, 1.0])


def make_problem(P, edges, m, delta=None):
    pb = RR.Problem(P, edges, m, 'closed')
    if delta is not None:
        pb.region = ShrunkRegion(m, delta)
    return pb


def safe_solve(pb, seed=None, nfev=1200, z0=None):
    try:
        return pb.solve(seed, nfev, z0=z0)
    except Exception:
        return np.inf, None, 0


def region_test(P, edges, m, starts, nfev, polish, polish_nfev, seed0, delta=None, tol=RR.TOL):
    """Sequential replica of cegar5x8.Tester.test (W = 1).  With delta, the state lives in the
    shrunk region, so every point automatically has triangle slack >= delta."""
    pb = make_problem(P, edges, m, delta)

    def good(c, z):
        return c < tol and z is not None and RR.interior(pb.state_info(z))

    res = []
    done = False
    for k in range(starts):
        c, z, _ = safe_solve(pb, seed0 + k, nfev)
        if z is None:
            continue
        res.append((c if np.isfinite(c) else np.inf, z))
        if good(c, z):
            done = True
            break
    res.sort(key=lambda r: r[0])
    best_c, best_z = (res[0][0], res[0][1]) if res else (np.inf, None)
    if not done and polish > 0 and res:
        for c0, z0 in res[:polish]:
            c, z, _ = safe_solve(pb, None, polish_nfev, z0=np.asarray(z0, float))
            if z is not None and np.isfinite(c) and c < best_c:
                best_c, best_z = c, z
            if good(best_c, best_z):
                break
    ok = good(best_c, best_z)
    retried = False
    if delta is None and (not ok) and best_c < tol and best_z is not None:
        retried = True
        rr = RR.interior_retry(P, edges, m, best_z, None, polish_nfev, tol)
        if rr is not None:
            ok = True
            best_c, best_z = rr
    return {'ok': bool(ok), 'cost': float(best_c), 'z': best_z, 'nstarts': len(res), 'retry': retried,
            'pb': pb}


# ---------------------------------------------------------------------------------------
def indep_verify(z, P, edges, m, delta=None):
    """Own re-computation from the raw parameter vector (closed-mode parametrization)."""
    z = np.asarray(z, float)
    nv = 3 * P
    V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
    a, b = z[6 * nv], z[6 * nv + 1]
    u, v = np.sin(a) ** 2, np.sin(b) ** 2
    h = 1.0 / (2 * m)
    d = 0.0 if delta is None else delta
    P00, P10, P11, P01 = (np.array([(1 + d) / 2, (1 + d) / 2]), np.array([1 + d - h, h]),
                          np.array([1.0, h]), np.array([1.0, 1.0]))
    s2, s3 = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
    g = np.array([1.0, s2 * s2, s3 * s3])
    out = {'s2': float(s2), 's3': float(s3), 'triangle_slack': float(s2 + s3 - 1.0),
           'bound_2m_ok': bool(2 * m * s3 >= 1.0 - 1e-15), 'ordered': bool(1.0 >= s2 >= s3 > 0)}
    raw_edge = max([abs(np.vdot(V[3 * x + i], g * V[3 * y + j])) for (x, i), (y, j) in edges] or [0.0])
    ortho = max(np.max(np.abs(V[3 * x:3 * x + 3].conj() @ V[3 * x:3 * x + 3].T - np.eye(3))) for x in range(P))
    U = []
    for x in range(P):
        A = V[3 * x:3 * x + 3].T            # columns = the setting's vectors
        W_, _, Vh = np.linalg.svd(A)
        U.append(W_ @ Vh)
    pol_edge = max([abs(np.vdot(U[x][:, i], g * U[y][:, j])) for (x, i), (y, j) in edges] or [0.0])
    coinc = []
    dmin = 2.0
    for x in range(P):
        for y in range(x + 1, P):
            for i in range(3):
                for j in range(3):
                    dd = 1.0 - abs(np.vdot(U[x][:, i], U[y][:, j])) ** 2
                    dmin = min(dmin, dd)
                    if dd < 1e-6:
                        coinc.append([[x, i], [y, j], float(dd)])
    # same-setting rays are orthonormal after polar decomposition; double-check distinctness
    same_min = min(1.0 - abs(np.vdot(U[x][:, i], U[x][:, j])) ** 2
                   for x in range(P) for i in range(3) for j in range(i + 1, 3))
    # identical bases (all three rays of two settings coincide)
    ident_settings = []
    for x in range(P):
        for y in range(x + 1, P):
            if sum(1 for c in coinc if c[0][0] == x and c[1][0] == y) >= 3:
                ident_settings.append([x, y])
    out.update({'raw_edge_max': float(raw_edge), 'raw_orthonormality_defect': float(ortho),
                'polar_edge_max': float(pol_edge), 'min_cross_ray_distance': float(dmin),
                'n_coincident_pairs': len(coinc), 'coincident_pairs': coinc[:12],
                'min_same_setting_distance': float(same_min), 'identical_settings': ident_settings})
    return out


# ---------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--sel', required=True, help='sample28 | coinc_true | rest | idx:1,2,3')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--starts', type=int, default=42)
    ap.add_argument('--nfev', type=int, default=1200)
    ap.add_argument('--polish', type=int, default=2)
    ap.add_argument('--polish-nfev', type=int, default=8000)
    ap.add_argument('--deltas', default='')
    ap.add_argument('--delta-starts', type=int, default=42)
    ap.add_argument('--skip-original', action='store_true')
    ap.add_argument('--perm-seed', type=int, default=-1)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(STATE))
    allk = list(range(len(st['cores'])))
    info = st['core_info']
    ex_nc = [k for k in allk if info[k]['kind'] == 'exact' and not info[k].get('exact_coincident')]
    ex_c = [k for k in allk if info[k]['kind'] == 'exact' and info[k].get('exact_coincident')]
    if a.sel == 'sample28':
        sel = ex_nc[:28]
    elif a.sel == 'coinc_true':
        sel = ex_c
    elif a.sel == 'rest':
        sel = ex_nc[28:]
    elif a.sel.startswith('idx:'):
        sel = [int(s) for s in a.sel[4:].split(',') if s]
    else:
        raise SystemExit('bad --sel')
    if a.perm_seed >= 0:
        rng = np.random.default_rng(a.perm_seed)
        sel = [sel[i] for i in rng.permutation(len(sel))]
    si, sn = map(int, a.shard.split('/'))
    sel = sel[si::sn]
    deltas = [float(x) for x in a.deltas.split(',') if x]
    rows = []
    t0 = time.time()
    for k in sel:
        C = st['cores'][k]
        ce, Pc, _ = CG.compress([tuple(map(tuple, e)) for e in C])
        row = {'core': k, 'n_edges': len(C), 'settings': Pc, 'it': info[k].get('it'),
               'rule': (info[k].get('certificate') or {}).get('rule'),
               'exact_coincident': info[k].get('exact_coincident')}
        if not a.skip_original:
            t1 = time.time()
            r = region_test(Pc, ce, M, a.starts, a.nfev, a.polish, a.polish_nfev, 91_000 + 1000 * k)
            row['orig'] = {'ok': r['ok'], 'cost': r['cost'], 'nstarts': r['nstarts'], 'retry': r['retry'],
                           'time': time.time() - t1}
            if r['z'] is not None:
                row['orig']['state_info'] = {kk: vv for kk, vv in r['pb'].state_info(r['z']).items()
                                             if kk in ('amplitudes_s1_1', 'triangle_slack', 'active')}
                row['orig']['verify'] = indep_verify(r['z'], Pc, ce, M)
                row['orig']['z'] = list(map(float, r['z']))
        for dlt in deltas:
            t1 = time.time()
            r = region_test(Pc, ce, M, a.delta_starts, a.nfev, a.polish, a.polish_nfev,
                            7_000_000 + 1000 * k + int(round(-np.log10(dlt))) * 100, delta=dlt)
            rd = {'ok': r['ok'], 'cost': r['cost'], 'nstarts': r['nstarts'], 'time': time.time() - t1}
            if r['z'] is not None:
                rd['verify'] = indep_verify(r['z'], Pc, ce, M, delta=dlt)
                rd['z'] = list(map(float, r['z']))
            row['delta_%g' % dlt] = rd
        rows.append(row)
        brief = {kk: (vv if not isinstance(vv, dict) else
                      {q: vv.get(q) for q in ('ok', 'cost', 'nstarts', 'retry', 'time')})
                 for kk, vv in row.items()}
        if 'orig' in row and 'verify' in row['orig']:
            vf = row['orig']['verify']
            brief['orig_slack'] = vf['triangle_slack']
            brief['orig_ncoinc'] = vf['n_coincident_pairs']
            brief['orig_polar_edge'] = vf['polar_edge_max']
        print(json.dumps(brief), flush=True)
        json.dump({'sel': a.sel, 'shard': a.shard, 'budget': vars(a), 'time_s': time.time() - t0, 'rows': rows},
                  open(a.out, 'w'), indent=1)
    print('DONE', time.time() - t0, flush=True)


if __name__ == '__main__':
    main()
