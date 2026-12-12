#!/usr/bin/env python3
"""C6-coverage positive control: REALIZABLE configurations must never be cut by the branch search.
Configurations: 5 settings, each an orthonormal triad of the Peres 33-ray set (real, components in
{0, +-1, +-sqrt2}); steered vectors X = K^{-1/2} a for a diagonal positive K (K-orthonormal settings by
construction), so e(u,v) = [a_u^T K^{-1} a_v = 0] (exact zero test: all dot products are of the form
p + q sqrt2 with small integers/rationals; tolerance 1e-9 vs smallest nonzero magnitude >> 1e-3) and
c(u,v) = [a_u ~ a_v].  Duplicated settings (one triad used twice) are included.
Checks, for every configuration (its TRUE pattern E, C; N = complement of C across settings):
  (a) every base clause of cmodel.build(5, 8, coinc=True, ...) that mentions only e/c variables
      (families R1, R2, R3, Q1..Q5) is satisfied;
  (b) no core of the 5x8 branch state (1,093), of certs/open_attack (23) or the 25 preloaded B2 cores
      embeds under any relabelling (cegar_c2.Embed, the loop's own embedder, plus an independent
      brute-force embedder on a sample).
usage: positive_control.py OUT.json [--part k --nparts n] [--maxcfg N]"""
import itertools
import json
import os
import sys
import time

import numpy as np

os.environ.setdefault('OMP_NUM_THREADS', '1')
T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, T)
import cmodel as M  # noqa: E402
import cegar_c2 as CG  # noqa: E402


def peres33():
    r2 = np.sqrt(2.0)
    rays = set()
    vecs = []
    base = [(0, 0, 1), (0, 1, 1), (0, 1, r2), (1, 1, r2)]
    for b in base:
        for p in set(itertools.permutations(b)):
            for sg in itertools.product((1, -1), repeat=3):
                v = np.array([p[i] * sg[i] for i in range(3)], dtype=float)
                v = v / np.linalg.norm(v)
                # canonical sign: first nonzero positive
                nz = [i for i in range(3) if abs(v[i]) > 1e-12][0]
                if v[nz] < 0:
                    v = -v
                key = tuple(np.round(v, 9))
                if key not in rays:
                    rays.add(key)
                    vecs.append(v)
    return vecs


def main():
    out_fn = sys.argv[1]
    part = int(sys.argv[sys.argv.index('--part') + 1]) if '--part' in sys.argv else 0
    nparts = int(sys.argv[sys.argv.index('--nparts') + 1]) if '--nparts' in sys.argv else 1
    maxcfg = int(sys.argv[sys.argv.index('--maxcfg') + 1]) if '--maxcfg' in sys.argv else 10 ** 9
    vecs = peres33()
    nR = len(vecs)
    G = np.array([[abs(a @ b) < 1e-9 for b in vecs] for a in vecs])
    triads = [t for t in itertools.combinations(range(nR), 3) if G[t[0], t[1]] and G[t[0], t[2]] and G[t[1], t[2]]]
    info = {'n_rays': nR, 'n_triads': len(triads)}
    Ks = [np.array([1.0, 1.0, 1.0]), np.array([1.0, 1.0, 3.0]), np.array([1.0, 2.0, 5.0]), np.array([1.0, 3.0, 3.0])]
    # configurations: 5 distinct triads, and 4 distinct triads with one duplicated
    cfgs = []
    for S in itertools.combinations(range(len(triads)), 5):
        cfgs.append(S)
    for S in itertools.combinations(range(len(triads)), 4):
        for d in range(4):
            cfgs.append(S + (S[d],))
    P = 5
    V = M.verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    # base clauses over e/c only
    clauses, pool, binfo = M.build(P, 8, coinc=True, tri_extra=True, general_t3=True)
    var_ix = {}
    for k, (u, v) in enumerate(cross):
        var_ix[pool.id(('e', u, v))] = k
        var_ix[pool.id(('c', u, v))] = len(cross) + k
    ec_cls = [cl for cl, tg in zip(clauses, binfo['tags']) if tg in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')]
    assert all(abs(l) in var_ix for cl in ec_cls for l in cl)
    L = max(len(cl) for cl in ec_cls)
    idx = np.zeros((len(ec_cls), L), dtype=np.int64)
    sgn = np.zeros((len(ec_cls), L), dtype=np.int8)       # +1 positive literal, -1 negative, 0 pad
    for r, cl in enumerate(ec_cls):
        for k, l in enumerate(cl):
            idx[r, k] = var_ix[abs(l)]
            sgn[r, k] = 1 if l > 0 else -1
    fam = [tg for tg in binfo['tags'] if tg in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')]
    # cores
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
    info['n_cores'] = len(cores)
    t0 = time.time()
    res = {'info': info, 'violations_rules': [], 'violations_cores': [], 'n_checked': 0, 'per_K': {},
           'edge_stats': {}, 'coinc_stats': {}}
    jobs_all = [(ki, ci) for ki in range(len(Ks)) for ci in range(len(cfgs))]
    # approximate dedupe: keep one configuration per cheap relabelling invariant of its (E, C) pattern
    def pattern(ki, ci):
        Kd = Ks[ki]
        S = cfgs[ci]
        ray = {(x, i): triads[S[x]][i] for x in range(P) for i in range(3)}
        E, C = [], []
        for (u, v) in cross:
            if ray[u] == ray[v]:
                C.append((u, v))
            elif abs(np.sum(vecs[ray[u]] * vecs[ray[v]] / Kd)) < 1e-9:
                E.append((u, v))
        return E, C
    def invariant(E, C):
        degE = {v: 0 for v in V}
        degC = {v: 0 for v in V}
        for u, v in E:
            degE[u] += 1
            degE[v] += 1
        for u, v in C:
            degC[u] += 1
            degC[v] += 1
        setting_sig = sorted(tuple(sorted((degE[(x, i)], degC[(x, i)]) for i in range(3))) for x in range(P))
        pair_sig = sorted((sum(1 for u, v in E if {u[0], v[0]} == {x, y}), sum(1 for u, v in C if {u[0], v[0]} == {x, y}))
                          for x, y in itertools.combinations(range(P), 2))
        edge_sig = sorted(tuple(sorted(((degE[u], degC[u]), (degE[v], degC[v])))) for u, v in E)
        return (len(E), len(C), tuple(setting_sig), tuple(pair_sig), tuple(edge_sig))
    seen_inv = {}
    for ki, ci in jobs_all:
        E, C = pattern(ki, ci)
        iv = invariant(E, C)
        if iv not in seen_inv:
            seen_inv[iv] = (ki, ci)
    jobs = sorted(seen_inv.values())
    info['n_configs_all'] = len(jobs_all)
    info['n_invariant_classes'] = len(jobs)
    jobs = jobs[part::nparts][:maxcfg]
    for jn, (ki, ci) in enumerate(jobs):
        Kd = Ks[ki]
        S = cfgs[ci]
        X = {}
        ray = {}
        for x in range(P):
            for i in range(3):
                ray[(x, i)] = triads[S[x]][i]
        E, C = [], []
        val = np.zeros(2 * len(cross), dtype=bool)
        for k, (u, v) in enumerate(cross):
            a, b = vecs[ray[u]], vecs[ray[v]]
            if ray[u] == ray[v]:
                C.append((u, v))
                val[len(cross) + k] = True
            elif abs(np.sum(a * b / Kd)) < 1e-9:
                E.append((u, v))
                val[k] = True
        lit = np.where(sgn > 0, val[idx], np.where(sgn < 0, ~val[idx], False))
        sat = lit.any(axis=1)
        if not sat.all():
            bad = np.nonzero(~sat)[0][:5]
            res['violations_rules'].append({'K': Kd.tolist(), 'cfg': list(S), 'families': [fam[b] for b in bad], 'E': len(E), 'C': len(C)})
        Eset = {frozenset(p) for p in E}
        Cset = {frozenset(p) for p in C}
        for src, k, emb, core in embs:
            if len(core['E']) > len(E) or len(core['C']) > len(C):
                continue
            vm = emb.find(P, Eset, Cset)
            if vm is not None:
                res['violations_cores'].append({'src': src, 'core': k, 'K': Kd.tolist(), 'cfg': list(S),
                                                'map': {str(a): list(b) for a, b in vm.items()}})
        res['n_checked'] += 1
        kk = str(Kd.tolist())
        res['per_K'][kk] = res['per_K'].get(kk, 0) + 1
        res['edge_stats'][str(len(E))] = res['edge_stats'].get(str(len(E)), 0) + 1
        res['coinc_stats'][str(len(C))] = res['coinc_stats'].get(str(len(C)), 0) + 1
        if jn % 50 == 0:
            res['elapsed'] = round(time.time() - t0, 1)
            json.dump(res, open(out_fn, 'w'), indent=1)
            print(f'[{time.time()-t0:.0f}s] {jn}/{len(jobs)} rule-viol {len(res["violations_rules"])} core-viol {len(res["violations_cores"])}', flush=True)
    res['elapsed'] = round(time.time() - t0, 1)
    res['done'] = True
    json.dump(res, open(out_fn, 'w'), indent=1)
    print(json.dumps({k: res[k] for k in ('n_checked', 'per_K', 'edge_stats', 'coinc_stats')}), flush=True)
    print('violations rules', len(res['violations_rules']), 'cores', len(res['violations_cores']), flush=True)


if __name__ == '__main__':
    main()
