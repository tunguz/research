#!/usr/bin/env python3
"""Adversarial coverage checks for track A3's 5x8 loop (claim C1).  Uses A2's region test
(attack/state/cores/region_real.test: same semantics as cegar5x8.Tester.test: random LM starts,
early exit on an interior realization, polish of the best starts, interior_retry) with 2 workers.

modes:
  pc_minus_edge  positive control: numerical cores of results/state.json with one edge deleted must be
                 realizable (the deletion filter kept each edge only because the trial without it
                 tested realizable); deletion-filter budget (21 starts x 1200 nfev, no polish).
  pc_random      positive control: random 5-setting configurations built at a random state inside the
                 region with 12 designed G-orthogonalities; full-proposal budget (42 x 1200, polish 3 x 6000).
  retest         stage-1-only numerical cores (blocked after 84 starts + 2 polishes because their
                 least residual was >= 1e-13), re-tested with fresh seeds and A2's standard budget
                 (200 x 1200, polish 6 x 25000); lowest residual first; checkpointed.
Usage: python -B coverage_checks.py MODE [--n N] [--minutes M]
"""
import argparse, itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))          # pc1816-unrestricted-5x8
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(1, os.path.join(ROOT, 'nonmax'))
import numpy as np  # noqa
import region_real as RR  # noqa
from multiprocessing import Pool  # noqa

STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1), parts


def tup(C):
    return [tuple(map(tuple, e)) for e in C]


def run_test(pool, edges, starts, nfev, polish, polish_nfev, seed0):
    ce, Pc, _ = compress(edges)
    t0 = time.time()
    ok, c, z, costs = RR.test(ce, Pc, pool, starts=starts, m=13, seed0=seed0, mode='closed', max_nfev=nfev,
                              polish=polish, polish_nfev=polish_nfev, return_all=True)
    pb = RR.Problem(Pc, ce, 13, 'closed')
    info = pb.state_info(z) if z is not None else None
    return {'ok': bool(ok), 'cost': float(c), 'starts_run': len(costs),
            'n_sub_tol_starts': int(sum(cc < RR.TOL for cc in costs)),
            'state': None if info is None else info['amplitudes_s1_1'], 'active': None if info is None else info['active'],
            'triangle_slack': None if info is None else info['triangle_slack'], 'time': time.time() - t0}


def pc_minus_edge(pool, n, rng):
    st = json.load(open(STATE))
    nu = [k for k, c in enumerate(st['core_info']) if c['kind'] != 'exact']
    pick = rng.choice(nu, size=min(n, len(nu)), replace=False)
    out = []
    for k in pick:
        C = tup(st['cores'][k])
        j = int(rng.integers(len(C)))
        trial = C[:j] + C[j + 1:]
        r = run_test(pool, trial, 21, 1200, 0, 6000, seed0=900_000 + 31 * int(k))
        r.update({'core_index': int(k), 'deleted_edge': j, 'core_edges': len(C), 'settings': st['core_info'][k]['settings_used']})
        print('minus-edge', r, flush=True)
        out.append(r)
    return out


def build_random(rng, P=5, m=13):
    reg = RR.Region(m, 'closed')
    u, v = rng.uniform(0.05, 1.0), rng.uniform(0.05, 0.95)
    s, _, _ = reg.amplitudes(u, v)
    g = np.array([1.0, s[0] ** 2, s[1] ** 2])
    G = np.diag(g)
    U = []
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    U.append(Q)
    design = []
    for x in range(1, P):
        prev = [(y, i) for y in range(x) for i in range(3)]
        a, b, c = [prev[t] for t in rng.choice(len(prev), size=3, replace=False)]
        A = np.array([U[a[0]][:, a[1]].conj() @ G, U[b[0]][:, b[1]].conj() @ G])
        f0 = np.linalg.svd(A)[2][-1].conj()
        f0 /= np.linalg.norm(f0)
        A1 = np.array([f0.conj(), U[c[0]][:, c[1]].conj() @ G])
        f1 = np.linalg.svd(A1)[2][-1].conj()
        f1 /= np.linalg.norm(f1)
        f2 = np.cross(f0.conj(), f1.conj())
        f2 /= np.linalg.norm(f2)
        M = np.stack([f0, f1, f2], axis=1)
        assert np.allclose(M.conj().T @ M, np.eye(3), atol=1e-10)
        U.append(M)
        design += [((a), (x, 0)), ((b), (x, 0)), ((c), (x, 1))]
    edges = []
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                if abs(U[x][:, i].conj() @ G @ U[y][:, j]) < 1e-10:
                    edges.append(((x, i), (y, j)))
    return edges, [1.0, float(s[0]), float(s[1])], design


def pc_random(pool, n, rng):
    out = []
    for t in range(n):
        edges, s, design = build_random(rng)
        r = run_test(pool, edges, 42, 1200, 3, 6000, seed0=1_000_000 + 997 * t)
        r2 = run_test(pool, edges, 21, 1200, 0, 6000, seed0=2_000_000 + 997 * t)
        rec = {'trial': t, 'true_state': s, 'n_edges': len(edges), 'full_budget': r, 'deletion_budget': r2}
        print('random', t, len(edges), 'edges, true s', np.round(s, 4), 'full ok', r['ok'], r['n_sub_tol_starts'], '/',
              r['starts_run'], '| deletion ok', r2['ok'], r2['n_sub_tol_starts'], '/', r2['starts_run'], flush=True)
        out.append(rec)
    return out


def retest(pool, n, minutes, outpath):
    st = json.load(open(STATE))
    s1 = [k for k, c in enumerate(st['core_info']) if c['kind'] != 'exact' and c.get('confirm_stage') == 1]
    s1.sort(key=lambda k: st['core_info'][k]['residual2'])
    done = json.load(open(outpath)) if os.path.exists(outpath) else []
    seen = {d['core_index'] for d in done}
    T0 = time.time()
    for k in s1[:n]:
        if k in seen:
            continue
        if time.time() - T0 > 60 * minutes:
            print('time cap reached', flush=True)
            break
        C = tup(st['cores'][k])
        r = run_test(pool, C, 200, 1200, 6, 25000, seed0=31_000_000 + 7919 * k)
        r.update({'core_index': k, 'it': st['core_info'][k]['it'], 'n_edges': len(C),
                  'settings': st['core_info'][k]['settings_used'], 'archived_residual2': st['core_info'][k]['residual2'],
                  'archived_active': st['core_info'][k]['active']})
        print('retest', k, 'ok', r['ok'], 'cost %.2e (archived %.2e)' % (r['cost'], r['archived_residual2']), r['active'],
              'starts', r['starts_run'], '%.0fs' % r['time'], flush=True)
        done.append(r)
        json.dump(done, open(outpath + '.tmp', 'w'), indent=1)
        os.replace(outpath + '.tmp', outpath)
    return done


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('mode')
    ap.add_argument('--n', type=int, default=10)
    ap.add_argument('--minutes', type=float, default=10)
    ap.add_argument('--seed', type=int, default=20261206)
    a = ap.parse_args()
    rng = np.random.default_rng(a.seed)
    with Pool(2) as pool:
        if a.mode == 'pc_minus_edge':
            res = pc_minus_edge(pool, a.n, rng)
            json.dump(res, open(os.path.join(HERE, 'pc_minus_edge.json'), 'w'), indent=1)
            print('SUMMARY ok', sum(r['ok'] for r in res), 'of', len(res))
        elif a.mode == 'pc_random':
            res = pc_random(pool, a.n, rng)
            json.dump(res, open(os.path.join(HERE, 'pc_random.json'), 'w'), indent=1)
            print('SUMMARY full ok', sum(r['full_budget']['ok'] for r in res), 'deletion ok',
                  sum(r['deletion_budget']['ok'] for r in res), 'of', len(res))
        elif a.mode == 'retest':
            res = retest(pool, a.n, a.minutes, os.path.join(HERE, 'retest_stage1.json'))
            print('SUMMARY retested', len(res), 'realizable', sum(r['ok'] for r in res))
