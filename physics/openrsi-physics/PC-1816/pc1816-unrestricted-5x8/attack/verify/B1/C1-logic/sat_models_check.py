#!/usr/bin/env python3
"""Check the SAT answers behind 'the two new sets are needed': for 25 certified cores alone, and for
25 + X4_core000 only / 25 + X4_core001 only, get a model, verify it satisfies every clause, decode it
and re-check it semantically with this file's own code: rules 1-3, <= 11 groups, groups use edges,
all 81 words excluded under the documented T1/T2/T3 semantics, and no relabelled image of any
blocked set contained in the edge set."""
import itertools
import json
import os
import sys

CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
sys.path.insert(0, NONMAX)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Solver  # noqa: E402
import graph_sat as GS  # noqa: E402
from sat_cross import base, block  # noqa: E402


def my_images(C, P):
    """own implementation: all images of edge set C under injective setting maps and outcome permutations"""
    parts = sorted({u[0] for e in C for u in e})
    out = set()
    for f in itertools.permutations(range(P), len(parts)):
        fm = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            pm = dict(zip(parts, perms))
            out.add(frozenset(tuple(sorted(((fm[u[0]], pm[u[0]][u[1]]), (fm[v[0]], pm[v[0]][v[1]])))) for u, v in C))
    return out

P, B = 4, 11


def semantic(edges, groups, blocked_sets):
    E = {frozenset(e) for e in edges}
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    V = [(x, i) for x in range(P) for i in range(3)]
    # rule 2
    for u in V:
        for x in range(P):
            if x != u[0]:
                assert sum(frozenset((u, (x, i))) in E for i in range(3)) <= 2, 'rule 2'
    # rule 1: no 4-cycle on 4 distinct vertices
    for quad in itertools.permutations(V, 4):
        p, q, r, s = quad
        if all(frozenset(pr) in E for pr in [(p, q), (q, r), (r, s), (s, p)]):
            raise AssertionError('rule 1 (C4)')
    # rule 3: no hexagon
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            if all(frozenset(((x, i), (y, j))) in E for i in range(3) for j in range(3) if j != perm[i]):
                raise AssertionError('rule 3')
    assert len(groups) <= B
    for g in groups:
        for u, v in itertools.combinations(g, 2):
            assert frozenset((u, v)) in E, 'group uses a non-edge'
    def nb(q, t): return bool(adj.get(q, set()) & set(t))
    for w in itertools.product(range(3), repeat=P):
        t = [(x, w[x]) for x in range(P)]
        ex = False
        for g in groups:
            if len(g) == 1:
                ex |= g[0] in t and nb(g[0], t)
            elif len(g) == 2:
                ex |= any(u in t and nb(u, t) for u in g)
            else:
                ex |= any(u in t and nb(u, t) for u in g) or all(nb(u, t) for u in g)
        assert ex, f'word {w} not excluded'
    for C in blocked_sets:
        for img in my_images([tuple(sorted((tuple(u), tuple(v)))) for u, v in C], P):
            assert not img <= frozenset(tuple(sorted(e)) for e in edges), 'contains a blocked image'
    return True


def main():
    cores = json.load(open(NONMAX + '/results/cegar_P4B11_state.json'))['cores']
    sel = [k for k in range(len(cores)) if os.path.exists(os.path.join(CERT, 'certificates', f'P4_core{k:03d}.json'))]
    x4 = json.load(open(CERT + '/exact_cegar_X4_state.json'))['cores']
    for label, extra in [('25 certified only', []), ('25 + X4_core000 only', [x4[0]]), ('25 + X4_core001 only', [x4[1]])]:
        cl, ev, ids, V, cross = base(P, B)
        sets = [cores[k] for k in sel] + extra
        block(cl, ev, sets, P)
        with Solver(name='cadical195', bootstrap_with=cl) as s:
            ok = s.solve()
            model = s.get_model() if ok else None
        if not ok:
            print(json.dumps({'formula': label, 'result': 'UNSAT'}), flush=True)
            continue
        ms = set(model)
        allsat = all(any(l in ms for l in c) for c in cl)
        edges, groups = GS.decode(model, ids, V, cross)
        groups = [[tuple(u) for u in g] for g in groups]
        sem = semantic([(tuple(u), tuple(v)) for u, v in edges], groups, sets)
        print(json.dumps({'formula': label, 'result': 'SAT', 'model_satisfies_all_clauses': allsat,
                          'semantic_check': sem, 'n_edges': len(edges), 'n_groups': len(groups)}), flush=True)


if __name__ == '__main__':
    main()
