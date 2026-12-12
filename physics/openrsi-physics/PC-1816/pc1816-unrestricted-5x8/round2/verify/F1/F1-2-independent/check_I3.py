#!/usr/bin/env python3
"""Verifier F1-2, part 1: model sanity + I/3 (7-cover construction, 7-clique)."""
import os, json, itertools, time, sys
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import Model, G_from_json

OUT = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
LAND = ROOT + '/round2/fourier/landscape'


def main():
    t0 = time.time()
    m = Model()
    res = {}
    # compare with stored config (input data only)
    cfgs = json.load(open(ROOT + '/attack/povm/families/data/cfg_queue1.json'))
    cfg = [c for c in cfgs if c['name'] == 'mubF6_s6:000|001|002|003|004|005'][0]
    dmax = 0
    for x in range(7):
        for o in range(3):
            v = np.array([complex(a, b) for a, b in cfg['alice'][x][o]])
            dmax = max(dmax, np.linalg.norm(v - m.rays[x][o]))
    res['ray_formula_vs_stored_maxdiff'] = dmax
    ninc = [int(i.sum()) for i in m.inc]
    # classify: Alice-ray lines
    is_ray = [any(abs(abs(np.vdot(v, a)) - 1) < 1e-9 for a in m.R) for v in m.lines]
    from collections import Counter
    res['n_special_lines'] = len(m.lines)
    res['incidence_hist_nonray'] = dict(Counter(n for n, r in zip(ninc, is_ray) if not r))
    res['incidence_hist_ray'] = dict(Counter(n for n, r in zip(ninc, is_ray) if r))
    print(res, flush=True)
    G = np.eye(3) / 3
    # --- the 7-cover at I/3
    trine = [g for g, n in enumerate(ninc) if n == 7]
    e3 = [g for g, v in enumerate(m.lines) if abs(abs(v[2]) - 1) < 1e-9][0]
    S = sum(np.outer(m.lines[g], m.lines[g].conj()) for g in trine)
    res['trine_lines'] = [np.round(m.lines[g], 4).tolist().__repr__() for g in trine]
    # is trine sum + c e3e3^ proportional to I ?
    v3 = m.lines[e3]
    P3 = np.outer(v3, v3.conj())
    # solve G = a*S + b*P3
    A = np.array([S.flatten(), P3.flatten()]).T
    coef, *_ = np.linalg.lstsq(A, G.flatten().astype(complex), rcond=None)
    resid = np.linalg.norm(A @ coef - G.flatten())
    T1 = m.hit[trine].all(axis=0) & m.hit[e3]
    res['trine_e3_povm'] = {'coef': [complex(c).real for c in coef], 'resid': float(resid),
                            'excluded': int(T1.sum())}
    # orthonormal bases of special lines and their excluded sets
    nl = len(m.lines)
    Gram = np.abs(np.array([[np.vdot(u, v) for v in m.lines] for u in m.lines]))
    bases = []
    for a, b, c in itertools.combinations(range(nl), 3):
        if Gram[a, b] < 1e-9 and Gram[a, c] < 1e-9 and Gram[b, c] < 1e-9:
            T = m.hit[a] & m.hit[b] & m.hit[c]
            bases.append(((a, b, c), int(T.sum()), T))
    sizes = Counter(s for _, s, _ in bases)
    res['n_orthonormal_special_bases'] = len(bases)
    res['basis_excluded_size_hist'] = {str(k): v for k, v in sorted(sizes.items())}
    b722 = [bb for bb in bases if bb[1] == 722]
    cov = T1.copy()
    for bb in b722:
        cov |= bb[2]
    res['n_722_bases'] = len(b722)
    res['cover_trine_e3_plus_all_722_bases_covers_all'] = bool(cov.all())
    # minimal: does trine+e3 + 6 of the 722 bases cover?
    best = None
    for comb in itertools.combinations(range(len(b722)), 6):
        c2 = T1.copy()
        for k in comb:
            c2 |= b722[k][2]
        if c2.all():
            best = comb
            break
    res['seven_cover_found'] = best is not None
    if best is not None:
        res['seven_cover_bases'] = [[int(g) for g in b722[k][0]] for k in best]
        res['seven_cover_lines'] = [[np.round(m.lines[g], 4).tolist().__repr__() for g in b722[k][0]] for k in best]
    # feasibility at I/3 of each of the 7 sets via primal LS (the 722-set is a basis: trivially G = (1/3) sum)
    # but check full closure: excluded set of the basis may allow more generators; feasibility is what matters
    # --- 7-clique at I/3 from the track (word indices; ordering = lexicographic product, same as ours)
    pc = json.load(open(LAND + '/point_clique.json'))
    cl = pc['I3']['clique']
    res['I3_clique_words'] = [m.words[i].tolist() for i in cl]
    pairs = []
    allinc = True
    for i, j in itertools.combinations(cl, 2):
        ok, val, cert = m.pair_incompatible(G, i, j)
        pairs.append([int(i), int(j), bool(ok), float(val), float(cert) if cert is not None else None])
        allinc &= ok
    res['I3_clique_pairs'] = pairs
    res['I3_clique_all_pairs_certified_incompatible'] = bool(allinc)
    res['I3_clique_worst_cert'] = max(p[4] for p in pairs)
    # extra: is every word excludable at I/3 (single-word feasibility via dual separation)?
    nun = 0
    for i in range(m.NW):
        lines, slots = m.elig_set([i])
        val, z = m.separate(G, lines, slots)
        if val < -1e-6:
            cert = m.certify_infeasible(G, lines, slots, z)
            if cert < -1e-7:
                nun += 1
    res['I3_unexcludable_words'] = nun
    res['time_s'] = time.time() - t0
    json.dump(res, open(OUT + '/check_I3.json', 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in res.items() if k not in ('I3_clique_pairs',)}, indent=1, default=str))


if __name__ == '__main__':
    main()
