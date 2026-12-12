#!/usr/bin/env python3
"""F2-5 stress: (1) max clique of the track's W'-incompatibility graph on the
180-word support, with threshold sensitivity; (2) independent recomputation of
pair compatibility over W' (552 exact cuts, float) with the rho-oracle of
indep.py; (3) independent check that all 7686 listed pairs are incompatible at
I/3 and that no other support pair is.  Numerical.  Writes results/pairs.json."""
import json
import os
import sys
import time
import itertools

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402

T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def max_clique(nodes, adj):
    best = []

    def bk(R, P, X):
        nonlocal best
        if not P and not X:
            if len(R) > len(best):
                best = list(R)
            return
        if len(R) + len(P) <= len(best):
            return
        u = max(P | X, key=lambda v: len(adj[v] & P))
        for v in list(P - adj[u]):
            bk(R + [v], P & adj[v], X & adj[v])
            P = P - {v}
            X = X | {v}
    bk([], set(nodes), set())
    return best


if __name__ == '__main__':
    t0 = time.time()
    pr = json.load(open(os.path.join(T, 'pairs_region_support.json')))
    words = sorted(set(a for a, b, m in pr) | set(b for a, b, m in pr))
    out = {'pairs_listed': len(pr), 'words_in_pairs': len(words)}
    margins = np.array([m for a, b, m in pr])
    out['track_incompatible_at_1e-7'] = int(np.sum(margins < -1e-7))
    hist = {}
    for th in [1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3]:
        adj = {w: set() for w in words}
        for a, b, m in pr:
            if m < -th:
                adj[a].add(b)
                adj[b].add(a)
        cl = max_clique(words, adj)
        hist[str(th)] = {'edges': int(np.sum(margins < -th)), 'max_clique': len(cl), 'clique': cl}
    out['track_threshold_sensitivity'] = hist
    out['track_margins_in_(-1e-4,-1e-9)'] = int(np.sum((margins < -1e-9) & (margins > -1e-4)))
    # independent recomputation
    geo = indep.Geo()
    cuts = indep.load_cuts(os.path.join(T, 'wcuts_exact_c1_float.json'))
    orcW = indep.Rho(geo, cuts)
    orcI = indep.Rho(geo, None)
    mine = []
    disagree = []
    for a, b, m in pr:
        E = geo.elig[a] & geo.elig[b]
        rI = orcI.rho(E)
        rW = orcW.rho(E)
        inc_mine = (not np.isnan(rW)) and np.isinf(rW)
        inc_track = m < -1e-7
        mine.append([a, b, rI, rW])
        if inc_mine != inc_track:
            disagree.append([a, b, m, rW])
    out['indep_all_listed_incompatible_at_I'] = all(r[2] > 1e-6 for r in mine)
    out['indep_min_rho_I_over_listed'] = float(min(r[2] for r in mine))
    out['indep_incompatible_over_Wprime'] = int(sum(1 for r in mine if np.isinf(r[3])))
    out['indep_failures'] = len(orcW.fail) + len(orcI.fail)
    out['disagreements_with_track'] = disagree[:50]
    out['n_disagreements'] = len(disagree)
    adj = {w: set() for w in words}
    for a, b, rI, rW in mine:
        if np.isinf(rW):
            adj[a].add(b)
            adj[b].add(a)
    cl = max_clique(words, adj)
    out['indep_max_clique'] = len(cl)
    out['indep_clique'] = cl
    # check completeness of the pair list: support pairs NOT listed must be compatible at I/3
    listed = set((min(a, b), max(a, b)) for a, b, m in pr)
    unl = [(a, b) for a, b in itertools.combinations(words, 2) if (a, b) not in listed]
    bad = []
    for a, b in unl:
        E = geo.elig[a] & geo.elig[b]
        r = orcI.rho(E)
        if not (r <= 1e-6):
            bad.append([a, b, r])
    out['unlisted_support_pairs'] = len(unl)
    out['unlisted_pairs_not_compatible_at_I'] = len(bad)
    out['unlisted_bad_examples'] = bad[:20]
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(HERE, 'results', 'pairs.json'), 'w'), indent=1, default=float)
    print(json.dumps({k: v for k, v in out.items() if k not in ('track_threshold_sensitivity',)}, default=float)[:3000])
    print(json.dumps({k: (v['edges'], v['max_clique']) for k, v in hist.items()}))
