#!/usr/bin/env python3
"""C6-coverage positive control 2: realizable configurations at a GENERIC complex K (Hermitian PD,
random eigenvectors, eigenvalue ratio up to 676 = 4 m^2 for 5x8) built greedily with shared rays
(coincidences, including duplicated settings) and engineered Hermitian orthogonalities:
  setting 0: X = K^{-1/2} U (U random unitary);
  setting x >= 1: first vector = an existing vector (coincidence) / orthogonal to two existing vectors /
  orthogonal to one; second vector K-orthogonal to the first and either orthogonal to an existing vector,
  or (when the first coincides with a vertex of setting y) another vertex of y, or random; third vector
  = the K-orthogonal complement.  Every setting is K-orthonormal by construction.
TRUE pattern: E = cross pairs with normalized |u^* v| < 1e-9; C = cross pairs with 1 - |cos|^2 < 1e-12;
configurations with borderline values (|cos| in [1e-9, 1e-6] or 1-|cos|^2 in [1e-12, 1e-8]) are discarded.
Checks as positive_control.py: (a) R1, R2, R3, Q1..Q5 clauses hold; (b) no core (1,093 branch + 23
open_attack + 25 B2) embeds (cegar_c2.Embed).
usage: positive_generic.py OUT.json --n 1500 --seed 1"""
import itertools
import json
import os
import sys
import time

import numpy as np

T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, T)
import cmodel as M  # noqa: E402
import cegar_c2 as CG  # noqa: E402


def rand_unitary(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / abs(np.diag(R)))


def build_config(rng, P=5):
    U = rand_unitary(rng)
    lam = np.exp(rng.uniform(0, np.log(676.0), size=3))
    lam[0] = 1.0
    K = U @ np.diag(lam) @ U.conj().T
    w, Vk = np.linalg.eigh(K)
    Kmh = Vk @ np.diag(w ** -0.5) @ Vk.conj().T
    X = {}
    B0 = Kmh @ rand_unitary(rng)
    for i in range(3):
        X[(0, i)] = B0[:, i]
    for x in range(1, P):
        ex = list(X.keys())
        r = rng.random()
        src = None
        if r < 0.35:
            src = ex[rng.integers(len(ex))]
            v0 = X[src].copy()
        elif r < 0.75:
            a, b = rng.choice(len(ex), size=2, replace=False)
            v0 = np.conj(np.cross(X[ex[a]], X[ex[b]]))
        else:
            a = X[ex[rng.integers(len(ex))]]
            z = rng.normal(size=3) + 1j * rng.normal(size=3)
            v0 = z - a * (a.conj() @ z) / (a.conj() @ a)
        if np.linalg.norm(v0) < 1e-6:
            return None
        Kv0 = K @ v0
        r2 = rng.random()
        if src is not None and r2 < 0.3:
            others = [(src[0], j) for j in range(3) if j != src[1]]
            v1 = X[others[rng.integers(2)]].copy()
        elif r2 < 0.8:
            c = X[ex[rng.integers(len(ex))]]
            v1 = np.cross(np.conj(Kv0), np.conj(c))
        else:
            z = rng.normal(size=3) + 1j * rng.normal(size=3)
            v1 = z - v0 * (Kv0.conj() @ z) / (Kv0.conj() @ v0)
        if np.linalg.norm(v1) < 1e-6:
            return None
        v2 = np.cross(np.conj(K @ v0), np.conj(K @ v1))
        if np.linalg.norm(v2) < 1e-6:
            return None
        Bx = [v0, v1, v2]
        for i in range(3):
            v = Bx[i]
            Bx[i] = v / np.sqrt(np.real(v.conj() @ K @ v))
        # K-orthonormality check
        Gm = np.array([[Bx[i].conj() @ K @ Bx[j] for j in range(3)] for i in range(3)])
        if np.max(abs(Gm - np.eye(3))) > 1e-8:
            return None
        for i in range(3):
            X[(x, i)] = Bx[i]
    return K, X


def main():
    out_fn = sys.argv[1]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 1500
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    rng = np.random.default_rng(seed)
    P = 5
    V = M.verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    clauses, pool, binfo = M.build(P, 8, coinc=True, tri_extra=True, general_t3=True)
    var_ix = {}
    for k, (u, v) in enumerate(cross):
        var_ix[pool.id(('e', u, v))] = k
        var_ix[pool.id(('c', u, v))] = len(cross) + k
    fams = ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')
    ec_cls = [cl for cl, tg in zip(clauses, binfo['tags']) if tg in fams]
    fam = [tg for tg in binfo['tags'] if tg in fams]
    L = max(len(cl) for cl in ec_cls)
    idx = np.zeros((len(ec_cls), L), dtype=np.int64)
    sgn = np.zeros((len(ec_cls), L), dtype=np.int8)
    for r, cl in enumerate(ec_cls):
        for k, l in enumerate(cl):
            idx[r, k] = var_ix[abs(l)]
            sgn[r, k] = 1 if l > 0 else -1
    st = json.load(open(os.path.join(T, 'runs/P5B8_branchC_final.json')))
    cores = [('branch', k, {key: [M.vk(tuple(p[0]), tuple(p[1])) for p in c[key]] for key in ('E', 'C', 'N')})
             for k, c in enumerate(st['cores'])]
    od = os.path.join(T, 'certs/open_attack')
    for fn in sorted(os.listdir(od)):
        c = json.load(open(os.path.join(od, fn)))
        cores.append(('open_attack', fn, {'E': [M.vk(tuple(p[0]), tuple(p[1])) for p in c.get('edges', [])],
                                          'C': [M.vk(tuple(p[0]), tuple(p[1])) for p in c.get('coincidences', [])],
                                          'N': [M.vk(tuple(p[0]), tuple(p[1])) for p in c.get('noncoincidences', [])]}))
    b2 = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
    for k, c in enumerate(b2['cores']):
        cores.append(('B2', k, {'E': [M.vk(tuple(p[0]), tuple(p[1])) for p in c], 'C': [], 'N': []}))
    embs = [(src, k, CG.Embed(core), core) for src, k, core in cores]
    t0 = time.time()
    res = {'seed': seed, 'n_target': n, 'n_cores': len(cores), 'built': 0, 'discarded_build': 0,
           'discarded_borderline': 0, 'checked': 0, 'violations_rules': [], 'violations_cores': [],
           'edge_hist': {}, 'coinc_hist': {}, 'max_edges': 0, 'max_coinc': 0}
    while res['checked'] < n:
        out = build_config(rng, P)
        if out is None:
            res['discarded_build'] += 1
            continue
        K, X = out
        E, C = [], []
        border = False
        val = np.zeros(2 * len(cross), dtype=bool)
        for k, (u, v) in enumerate(cross):
            a, b = X[u], X[v]
            cs = abs(a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
            if 1 - cs ** 2 < 1e-12:
                C.append((u, v))
                val[len(cross) + k] = True
            elif cs < 1e-9:
                E.append((u, v))
                val[k] = True
            elif cs < 1e-6 or (1 - cs ** 2) < 1e-8:
                border = True
        if border:
            res['discarded_borderline'] += 1
            continue
        lit = np.where(sgn > 0, val[idx], np.where(sgn < 0, ~val[idx], False))
        sat = lit.any(axis=1)
        if not sat.all():
            bad = np.nonzero(~sat)[0][:5]
            res['violations_rules'].append({'families': [fam[b] for b in bad], 'E': [list(map(list, p)) for p in E],
                                            'C': [list(map(list, p)) for p in C]})
        Eset = {frozenset(p) for p in E}
        Cset = {frozenset(p) for p in C}
        for src, k, emb, core in embs:
            if len(core['E']) > len(E) or len(core['C']) > len(C):
                continue
            vm = emb.find(P, Eset, Cset)
            if vm is not None:
                res['violations_cores'].append({'src': src, 'core': k, 'E': [list(map(list, p)) for p in E],
                                                'C': [list(map(list, p)) for p in C],
                                                'map': {str(a): list(b) for a, b in vm.items()}})
        res['checked'] += 1
        res['edge_hist'][str(len(E))] = res['edge_hist'].get(str(len(E)), 0) + 1
        res['coinc_hist'][str(len(C))] = res['coinc_hist'].get(str(len(C)), 0) + 1
        res['max_edges'] = max(res['max_edges'], len(E))
        res['max_coinc'] = max(res['max_coinc'], len(C))
        if res['checked'] % 200 == 0:
            res['elapsed'] = round(time.time() - t0, 1)
            json.dump(res, open(out_fn, 'w'), indent=1)
            print(f'[{time.time()-t0:.0f}s] {res["checked"]} rule-viol {len(res["violations_rules"])} core-viol {len(res["violations_cores"])}', flush=True)
    res['elapsed'] = round(time.time() - t0, 1)
    res['done'] = True
    json.dump(res, open(out_fn, 'w'), indent=1)
    print(json.dumps({k: res[k] for k in ('checked', 'discarded_build', 'discarded_borderline', 'edge_hist', 'coinc_hist', 'max_edges', 'max_coinc')}))
    print('violations rules', len(res['violations_rules']), 'cores', len(res['violations_cores']), flush=True)


if __name__ == '__main__':
    main()
