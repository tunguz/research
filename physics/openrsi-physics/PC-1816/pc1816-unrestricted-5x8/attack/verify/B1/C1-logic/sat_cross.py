#!/usr/bin/env python3
"""C1 adversarial check: rebuild the 4x11 CNF exactly as sat_recheck.py does, compare it with the
saved sat_proof CNF, and re-solve with several independent SAT solvers; also test which of the two
new X4 sets are actually needed.  Writes JSON lines to stdout.  Run with python -B (no pycache)."""
import gzip
import itertools
import json
import os
import sys
import time

CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
sys.path.insert(0, NONMAX)

from pysat.solvers import Solver  # noqa: E402
import graph_sat as GS  # noqa: E402
import symbreak  # noqa: E402
from cegar import images, canon  # noqa: E402


def base(P=4, B=11):
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    clauses = list(cnf.clauses)

    def ev(u, v):
        u, v = canon((u, v))
        return ids.id(('e', u, v))

    clauses += symbreak.clauses(P, ev, ids)
    return clauses, ev, ids, V, cross


def block(clauses, ev, sets, P=4):
    n = 0
    for C in sets:
        C = [tuple(map(tuple, e)) for e in C]
        for img in images(C, P):
            clauses.append([-ev(u, v) for u, v in img])
            n += 1
    return n


def solve(clauses, name, timeout_note=''):
    t0 = time.time()
    with Solver(name=name, bootstrap_with=clauses) as s:
        ok = s.solve()
    return ('SAT' if ok else 'UNSAT'), round(time.time() - t0, 1)


def main():
    P, B = 4, 11
    cores = json.load(open(os.path.join(NONMAX, 'results', 'cegar_P4B11_state.json')))['cores']
    sel = [k for k in range(len(cores)) if os.path.exists(os.path.join(CERT, 'certificates', f'P4_core{k:03d}.json'))]
    x4 = json.load(open(os.path.join(CERT, 'exact_cegar_X4_state.json')))['cores']
    print(json.dumps({'n_saved': len(cores), 'certified_sel': sel, 'n_x4': len(x4)}), flush=True)

    # 1. rebuilt CNF (25 certified + 2 X4) vs saved CNF
    cl, ev, ids, V, cross = base(P, B)
    nb = len(cl)
    block(cl, ev, [cores[k] for k in sel] + x4, P)
    saved = []
    with gzip.open(os.path.join(CERT, 'sat_proof', 'P4B11_exact.cnf.gz'), 'rt') as f:
        hdr = f.readline().split()
        for line in f:
            lits = list(map(int, line.split()))
            assert lits[-1] == 0
            saved.append(lits[:-1])
    same_order = (saved == cl)
    ms = sorted(tuple(sorted(c)) for c in saved)
    mr = sorted(tuple(sorted(c)) for c in cl)
    print(json.dumps({'saved_header': hdr, 'saved_clauses': len(saved), 'rebuilt_clauses': len(cl),
                      'base_clauses': nb, 'identical_in_order': same_order, 'identical_as_multiset': ms == mr}),
          flush=True)

    # 2. independent solvers on the exact formula
    for name in ['glucose4', 'minisat22', 'lingeling', 'maplechrono', 'cadical153']:
        try:
            r, t = solve(cl, name)
        except Exception as ex:  # noqa: BLE001
            r, t = f'error: {ex}', None
        print(json.dumps({'formula': '25 certified + X4_core000 + X4_core001', 'solver': name, 'result': r,
                          'seconds': t}), flush=True)

    # 3. which X4 sets are needed?
    for label, extra in [('25 certified + X4_core000 only', [x4[0]]), ('25 certified + X4_core001 only', [x4[1]])]:
        c2, ev2, ids2, V2, cross2 = base(P, B)
        block(c2, ev2, [cores[k] for k in sel] + extra, P)
        r, t = solve(c2, 'cadical195')
        r2, t2 = solve(c2, 'glucose4')
        print(json.dumps({'formula': label, 'cadical195': r, 's1': t, 'glucose4': r2, 's2': t2}), flush=True)


if __name__ == '__main__':
    main()
