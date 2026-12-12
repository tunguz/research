#!/usr/bin/env python3
"""C8 stress test, part 4 (pure combinatorics): relation between track B2's 25 exact cores, the 47
single-edge-deletion remainders that numeric_control.py reported as numerically unrealizable, and the 28
archived numerical cores (nonmax/results/cegar_P4B11_state.json).

For every B2 core and every such remainder S, list the archived cores C that embed into S (some relabelling
of settings and of outcomes inside each setting maps C into a subset of S), and whether a B2 core equals an
archived core up to relabelling.  Supports or undercuts the track's explanation that the combinatorial cores
differ from the archived numerical ones because they contain smaller (numerical) obstructions.
"""
import itertools
import json
import os

import c8lib as L


def canon(e):
    u, v = e
    return (u, v) if u < v else (v, u)


def images(core, P):
    parts = sorted({u[0] for e in core for u in e})
    out = set()
    for f in itertools.permutations(range(P), len(parts)):
        fm = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            pm = dict(zip(parts, perms))
            out.add(frozenset(canon(((fm[u[0]], pm[u[0]][u[1]]), (fm[v[0]], pm[v[0]][v[1]]))) for u, v in core))
    return out


def main():
    st = json.load(open(os.path.join(L.B2, 'state_fresh.json')))
    ref = json.load(open(os.path.join(L.B2, 'numeric_control.json')))
    arch = json.load(open(os.path.join(L.NONMAX, 'results', 'cegar_P4B11_state.json')))
    b2 = [L.edges_from_json(c) for c in st['cores']]
    ac = [L.edges_from_json(c) for c in arch['cores']]
    aimg = [images(c, 4) for c in ac]
    res = {'b2_equal_to_archived': {}, 'b2_contains_archived': {}, 'remainders': []}
    for k, C in enumerate(b2):
        S = frozenset(C)
        eq = [j for j, im in enumerate(aimg) if len(ac[j]) == len(C) and S in im]
        sub = [j for j, im in enumerate(aimg) if len(ac[j]) < len(C) and any(x <= S for x in im)]
        res['b2_equal_to_archived'][k] = eq
        res['b2_contains_archived'][k] = sub
    for k, row in enumerate(ref['rows']):
        for idx, d in enumerate(row['drop_one']):
            if d['realizable']:
                continue
            e = canon(tuple(map(tuple, d['dropped'])))
            S = frozenset(f for f in b2[k] if f != e)
            sub = [j for j, im in enumerate(aimg) if len(ac[j]) <= len(S) and any(x <= S for x in im)]
            res['remainders'].append({'core': k, 'drop_index': idx, 'dropped': d['dropped'], 'edges': len(S),
                                      'archived_cores_embedded': sub})
    n_rem_with = sum(1 for r in res['remainders'] if r['archived_cores_embedded'])
    res['summary'] = {
        'b2_cores_equal_to_an_archived_core': sum(1 for v in res['b2_equal_to_archived'].values() if v),
        'b2_cores_properly_containing_an_archived_core': sum(1 for v in res['b2_contains_archived'].values() if v),
        'unrealizable_remainders': len(res['remainders']),
        'remainders_containing_an_archived_core': n_rem_with,
        'b2_cores_with_some_unrealizable_remainder': len({r['core'] for r in res['remainders']}),
    }
    with open(os.path.join(L.HERE, 'archived_embed.json'), 'w') as f:
        json.dump(res, f, indent=1)
    print(json.dumps(res['summary']))
    print('equal:', {k: v for k, v in res['b2_equal_to_archived'].items() if v})
    print('contains:', {k: v for k, v in res['b2_contains_archived'].items() if v})


if __name__ == '__main__':
    main()
