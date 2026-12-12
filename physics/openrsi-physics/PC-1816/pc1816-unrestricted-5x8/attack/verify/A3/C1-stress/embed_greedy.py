#!/usr/bin/env python3
"""Positive control at NON-maximal states (verifier A3/C1-stress).

nonmax/results/greedy_rich.json holds 48 configurations (Alice unitaries U, state eigenvalues g)
grown greedily while keeping a numerical realization.  For each one we recompute its full
G-adjacency graph (|phi_u^* G phi_v| < ADJ_TOL over all cross-setting pairs), check whether its
state lies in the admissible region (s1 < s2 + s3, s1 <= 26 s3 with s = sorted sqrt(g)), whether
its 15 rays are pairwise distinct, and whether any of the 583 learned cores (165 preloaded + 418
new) embeds into its G-adjacency graph.  An embedding into a configuration realized inside the
region would make that core realizable there (i.e. falsely blocked).
Writes embed_greedy.json.
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from embed_libraries import embed, STATE, PRE  # noqa: E402

ADJ_TOL = 1e-7


class CfgLib:
    def __init__(self, U, g):
        P = U.shape[0]
        self.bases = [(3 * x, 3 * x + 1, 3 * x + 2) for x in range(P)]
        self.nb = P
        V = np.array([U[x][:, i] for x in range(P) for i in range(3)])
        n = len(V)
        Gm = np.abs(V.conj() @ np.diag(g) @ V.T)
        same = np.abs(np.abs(V.conj() @ V.T) - 1) < 1e-6
        self.orth = np.zeros((n, n), bool)
        for a in range(n):
            for b in range(n):
                if a // 3 != b // 3 and Gm[a, b] < ADJ_TOL * max(g):
                    self.orth[a, b] = True
        # identify coincident rays: map to representative ids so 'distinct' check works
        rep = list(range(n))
        for a in range(n):
            for b in range(a):
                if a // 3 != b // 3 and same[a, b]:
                    rep[a] = rep[b]
                    break
        self.rep = rep
        self.bases_rep = [tuple(rep[i] for i in bb) for bb in self.bases]
        self.orth_nodes = {r: [(b, j) for b in range(self.nb) for j in range(3) if self.orth[r, self.bases[b][j]]]
                           for r in range(n)}
        self.min_cross_dist = float(min(1 - abs(np.vdot(V[a], V[b])) ** 2 for a in range(n) for b in range(n)
                                        if a // 3 != b // 3))
        self.n_adj = int(self.orth.sum() // 2)
        self.Gm = Gm


def main():
    data = json.load(open(os.path.join(ROOT, 'nonmax/results/greedy_rich.json')))
    st = json.load(open(STATE))
    pre = json.load(open(PRE))['cores']
    cores = [('pre', i, c['edges'], bool(c['exact'])) for i, c in enumerate(pre)]
    cores += [('new', i, C, inf['kind'] == 'exact') for i, (C, inf) in enumerate(zip(st['cores'], st['core_info']))]
    out = {'configs': [], 'hits': []}
    for k, d in enumerate(data):
        U = np.array(d['U_re']) + 1j * np.array(d['U_im'])
        g = np.array(d['g'], float)
        s = np.sort(np.sqrt(g))[::-1]
        s = s / s[0]
        in_region = bool(s[0] < s[1] + s[2] and s[0] <= 26 * s[2])
        lib = CfgLib(U, g)
        # residual of the recorded edges, and unitarity
        unit = float(max(np.max(np.abs(U[x].conj().T @ U[x] - np.eye(3))) for x in range(U.shape[0])))
        rec = [float(lib.Gm[3 * u[0] + u[1], 3 * v[0] + v[1]]) for u, v in d['edges']]
        hits = []
        for src, i, C, ex in cores:
            # embed() checks distinctness through lib.bases ray ids; use representative ids for that
            saved = lib.bases
            emb = embed(C, lib, distinct=False)
            if emb is not None:
                distinct_ok = len(set(r for b in lib.bases_rep for r in b)) == 15
                hits.append({'src': src, 'index': i, 'exact': ex, 'embedding': emb,
                             'config_rays_distinct': distinct_ok})
            lib.bases = saved
        info = {'k': k, 'seed': d.get('seed'), 's_sorted': s.tolist(), 'in_region': in_region,
                'triangle_slack': float(s[1] + s[2] - s[0]), 's3/s1': float(s[2]),
                'n_recorded_edges': len(d['edges']), 'max_recorded_edge_residual': max(rec) if rec else None,
                'n_adjacent_pairs_at_tol': lib.n_adj, 'unitarity_defect': unit,
                'min_cross_ray_distance': lib.min_cross_dist, 'n_core_hits': len(hits)}
        out['configs'].append(info)
        for h in hits:
            h['config'] = k
            h['config_in_region'] = in_region
        out['hits'].extend(hits)
        print(info, flush=True)
    out['summary'] = {'n_configs': len(data), 'in_region': sum(c['in_region'] for c in out['configs']),
                      'hits_total': len(out['hits']),
                      'hits_in_region_configs': sum(h['config_in_region'] for h in out['hits'])}
    print(out['summary'])
    json.dump(out, open(os.path.join(HERE, 'embed_greedy.json'), 'w'), indent=1, default=list)


if __name__ == '__main__':
    main()
