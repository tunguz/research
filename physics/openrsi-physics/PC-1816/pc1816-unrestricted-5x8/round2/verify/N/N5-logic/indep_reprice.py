#!/usr/bin/env python3
"""Independent re-pricing of the final robust duals (N5 audit).

Input: results/check_<tag>.json written by my_robust_cg.py (path-redirected copy of
track N's robust_cg.py) with the final restricted-master duals mu.
Test: max mu(T) over word sets T that ONE Bob setting can exclude at SOME G in the
EXACT W (all words), using ROUND ONE's code: search/povm_check.Cone(anyG=True)
(CVXPY Hermitian PSD formulation, every word constraint, no Gell-Mann box, no
active-word subset) and search/povm_check.max_weight_feasible (exact DFS).
If the max is <= 1, then sum(mu) is a lower bound on the fractional POVM cover at
every G in W (Farley).  Also: explicit list of all pairs among the support words.
NUMERICAL.  Output: results/reprice_<tag>.json"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(ROOT, 'search'))
import numpy as np  # noqa: E402
import warnings  # noqa: E402
warnings.filterwarnings('ignore')
import library_sweep as LS  # noqa: E402
import povm_check as PC  # noqa: E402
from evaluator import Config  # noqa: E402


def main():
    tag = sys.argv[1]
    o = json.load(open(os.path.join(OUT, 'results', 'check_%s.json' % tag)))
    lib, idx = o['lib'], o['idx']
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    C = Config(alice)
    mu = np.array(o['final_mu'])
    t0 = time.time()
    cone = PC.Cone(C, None, anyG=True)
    sup = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    out = {'lib': lib, 'idx': idx, 'tag': tag, 'sum_mu': float(mu.sum()), 'support': sup,
           'weights': [float(mu[i]) for i in sup], 'n_words': len(C.words), 'n_generators': len(cone.masks)}
    # explicit pairs among support words (weight of pair > 1 would break the bound)
    elig = {}
    for w in sup:
        e = 0
        for g, mk in enumerate(cone.masks):
            if (mk >> w) & 1:
                e |= 1 << g
        elig[w] = e
    single = {w: bool(cone.feasible(elig[w])) for w in sup}
    out['singletons_feasible'] = sum(single.values())
    pairs = []
    for a, b in itertools.combinations(sup, 2):
        if mu[a] + mu[b] <= 1 + 1e-9:
            continue
        E = elig[a] & elig[b]
        f = bool(E != 0 and cone.feasible(E))
        pairs.append([a, b, float(mu[a] + mu[b]), f])
    out['heavy_pairs_tested'] = len(pairs)
    out['heavy_pairs_feasible'] = [p for p in pairs if p[3]]
    print('pairs done', len(pairs), 'feasible', len(out['heavy_pairs_feasible']), '%.1fs' % (time.time() - t0), flush=True)
    found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 0.0, node_limit=200000)
    out['max_weight'] = float(wbest)
    out['max_T'] = found[0] if found else None
    out['dfs_nodes'] = nodes
    out['n_cone_solves'] = len(cone.cache)
    if found is not None and hasattr(cone, 'Gfound') and found[1] in cone.Gfound:
        G = cone.Gfound[found[1]]
        out['witness_G_eig'] = [float(x) for x in np.linalg.eigvalsh((G + G.conj().T) / 2)]
    out['farley_bound_exact_W'] = float(mu.sum() / max(1.0, wbest))
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(OUT, 'results', 'reprice_%s.json' % tag), 'w'), indent=1)
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    main()
