#!/usr/bin/env python3
"""Build G-adjacency graphs (at G = I) of two known realizable 5-setting Alice configurations,
read as data: Cabello's pinned control game (pc1816-agent-kit/projective/control-game.json) and
the real analogue (followup/real-analogue-game.json).  Reports cross-setting orthogonal pairs,
coincident rays across settings, rule 1-3 status, and Astra's find_obstruction verdicts.
Writes control_graphs.json next to this file."""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))          # pc1816-unrestricted-5x8
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction  # noqa


def val(z):
    if isinstance(z, (int, float)):
        return complex(z)
    if isinstance(z, list) and len(z) == 2 and all(isinstance(r, list) for r in z):
        (a, r0), (i0, b) = z
        return complex(a, b * 3 ** 0.5)
    if isinstance(z, list) and len(z) == 2:
        return complex(z[0], z[1])
    raise ValueError(z)


def load(path):
    g = json.load(open(path))
    al = []
    for base in g['alice']:
        B = []
        for e in base:
            v = np.array([val(z) for z in e['vector']], complex)
            B.append(v / np.linalg.norm(v))
        al.append(np.array(B))
    return g, al


def analyse(al, name):
    P = len(al)
    for x in range(P):
        assert np.allclose(al[x].conj() @ al[x].T, np.eye(3), atol=1e-12), (name, x)
    edges, coinc = [], []
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                ip = abs(np.vdot(al[x][i], al[y][j]))
                if ip < 1e-12:
                    edges.append([[x, i], [y, j]])
                if abs(ip - 1) < 1e-12:
                    coinc.append([[x, i], [y, j]])
    adj = {}
    for u, v in edges:
        adj.setdefault(tuple(u), set()).add(tuple(v)); adj.setdefault(tuple(v), set()).add(tuple(u))
    V = [(x, i) for x in range(P) for i in range(3)]
    c4 = 0
    for a, b in itertools.combinations(V, 2):
        common = adj.get(a, set()) & adj.get(b, set())
        common = [w for w in common if w[0] not in (a[0], b[0]) or True]
        if len(common) >= 2:
            c4 += 1
    maxnb = max([sum(1 for w in adj.get(u, ()) if w[0] == y) for u in V for y in range(P)] or [0])
    out = {'name': name, 'P': P, 'n_edges': len(edges), 'edges': edges, 'coincident_pairs_across_settings': coinc,
           'pairs_with_>=2_common_neighbours (C4s, rule 1)': c4, 'max_neighbours_in_one_setting (rule 2)': maxnb}
    for L in (4, 6):
        for dist in (True, False):
            ob = find_obstruction(P, [tuple(map(tuple, e)) for e in edges], L, dist)
            out[f'find_obstruction_L{L}_distinct{dist}'] = None if ob is None else {k: (list(v) if isinstance(v, tuple) else v) for k, v in ob.items()}
    return out


if __name__ == '__main__':
    res = []
    g, al = load(os.path.join(ROOT, '..', 'pc1816-agent-kit', 'projective', 'control-game.json'))
    print('control state:', g.get('state'))
    res.append(analyse(al, 'cabello_control_5x9'))
    g2, al2 = load(os.path.join(ROOT, 'followup', 'real-analogue-game.json'))
    print('real analogue state:', g2.get('state'))
    res.append(analyse(al2, 'real_analogue_5x11'))
    for r in res:
        print(r['name'], 'edges', r['n_edges'], 'coincident', len(r['coincident_pairs_across_settings']),
              'C4 pairs', r['pairs_with_>=2_common_neighbours (C4s, rule 1)'], 'maxnb', r['max_neighbours_in_one_setting (rule 2)'],
              {k: (None if v is None else v.get('rule')) for k, v in r.items() if k.startswith('find_obstruction')})
    json.dump(res, open(os.path.join(HERE, 'control_graphs.json'), 'w'), indent=1)
