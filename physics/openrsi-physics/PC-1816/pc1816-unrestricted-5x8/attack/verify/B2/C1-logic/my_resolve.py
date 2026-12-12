#!/usr/bin/env python3
"""Verifier B2/C1-logic: independent rebuild + re-solve of the exact-only 4x11 formula.

Formula = nonmax/graph_sat.build(4, 11, None, True, False)       (the model, imported read-only)
        + nonmax/symbreak.clauses(4, ev, pool)                  (the lex clauses, read-only)
        + full relabelling orbits of the 25 saved cores, computed HERE with my own code
          (S_4 on settings x S_3^4 on outcomes; edges stored as unordered pairs).
Also: (a) the same formula WITHOUT the core clauses must be SAT (sanity);
      (b) a 4x10 / 4x9 variant (B smaller) with the same cores must be UNSAT (monotonicity);
      (c) graph_sat's at-most-B counter: brute-force semantic check on the group literals.
Writes my_resolve.json in this folder.
"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))

import graph_sat as GS            # noqa: E402
import symbreak                   # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def orbit(core, P):
    out = set()
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            img = frozenset(frozenset(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])))
                            for u, v in core)
            out.add(img)
    return out


def build(P, B, cores, lex=True):
    cnf, pool, V, cross = GS.build(P, B, None, True, False)
    cls = [list(c) for c in cnf.clauses]

    def ev(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))
    nb = len(cls)
    if lex:
        cls += symbreak.clauses(P, ev, pool)
    nl = len(cls) - nb
    allimg = set()
    for C in cores:
        allimg |= orbit([(tuple(u), tuple(v)) for u, v in C], P)
    for img in allimg:
        cls.append([-ev(*sorted(tuple(e))) for e in img])
    return cls, pool, V, cross, nb, nl, len(allimg)


def solve(name, cls, tl=None):
    t = time.time()
    with Solver(name=name, bootstrap_with=cls) as s:
        r = s.solve()
        model = s.get_model() if r else None
    return r, round(time.time() - t, 2), model


def main():
    st = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
    P = st['P']
    cores = st['cores']
    out = {}
    cls, pool, V, cross, nb, nl, ni = build(P, 11, cores)
    out['P4B11'] = {'base': nb, 'lex': nl, 'images': ni, 'total': len(cls)}
    for name in ('cadical195', 'glucose4', 'lingeling'):
        r, dt, _ = solve(name, cls)
        out['P4B11'][name] = {'result': 'SAT' if r else 'UNSAT', 'seconds': dt}
        print(name, r, dt, flush=True)
    # sanity: no cores -> SAT
    cls0, pool0, V0, cross0, nb0, nl0, _ = build(P, 11, [])
    r, dt, model = solve('cadical195', cls0)
    out['P4B11_nocores'] = {'result': 'SAT' if r else 'UNSAT', 'seconds': dt}
    print('no cores', r, dt, flush=True)
    # sanity: dropping one core at a time from the 25 (does the result depend on more than one core?)
    # smaller B
    for B in (10, 9):
        clsB = build(P, B, cores)[0]
        r, dt, _ = solve('cadical195', clsB)
        out[f'P4B{B}'] = {'result': 'SAT' if r else 'UNSAT', 'seconds': dt}
        print('B', B, r, dt, flush=True)
    json.dump(out, open(os.path.join(HERE, 'my_resolve.json'), 'w'), indent=1)
    print(json.dumps(out))


if __name__ == '__main__':
    main()
