#!/usr/bin/env python3
"""Solver sanity variants of the proved CNFs (C1-logic verifier).

  nolex      : CNF minus the lex section (no symmetry breaking).  For P=3 this removes any reliance
               on the lex-leader step if it finishes UNSAT.
  nolex_wlogedge : nolex plus the unit e((0,0),(1,0)) (sound: a game has a cross edge; relabel it).
  nocoverage : CNF minus the word-coverage clauses (all-positive c/d clauses).  Must be SAT: the
               model + closure + lex constraints alone must not be contradictory (a contradiction
               there would mean the clause set excludes realizable configurations).
usage: solve_variants.py NAME VARIANT TIME_LIMIT_SECONDS [SOLVER (default cadical195)]
"""
import gzip
import json
import sys
import threading
import time


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


def main():
    name, variant, tl = sys.argv[1], sys.argv[2], float(sys.argv[3])
    from pysat.solvers import Solver
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(name + '.varmap.json.gz', 'rt')).items()}
    sections = json.load(open(name + '.sections.json'))
    clauses = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(x)
    keep = []
    pos = 0
    dropped = 0
    for sname, n in sections:
        for cl in clauses[pos:pos + n]:
            if variant in ('nolex', 'nolex_wlogedge') and sname == 'lex':
                dropped += 1
                continue
            if variant == 'nocoverage' and sname == 'base':
                ks = {vm[abs(l)][0] for l in cl}
                if ks <= {'c', 'd'} and all(l > 0 for l in cl):
                    dropped += 1
                    continue
            keep.append(cl)
        pos += n
    if variant == 'nolex_wlogedge':
        # WLOG (relabel settings and outcomes): some cross edge exists, so e((0,0),(1,0)) can be assumed
        obj2id = {o: i for i, o in vm.items()}
        keep.append([obj2id[('e', (0, 0), (1, 0))]])
    sname_solver = sys.argv[4] if len(sys.argv) > 4 else 'cadical195'
    s = Solver(name=sname_solver, bootstrap_with=keep)
    timer = threading.Timer(tl, lambda: s.interrupt())
    timer.start()
    t0 = time.time()
    res = s.solve_limited(expect_interrupt=True)
    timer.cancel()
    out = {'name': name, 'variant': variant, 'solver': sname_solver, 'dropped_clauses': dropped, 'kept_clauses': len(keep),
           'result': {True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[res], 'seconds': round(time.time() - t0, 1),
           'time_limit': tl}
    if res:
        m = set(l for l in s.get_model() if l > 0)
        out['true_edges'] = sum(1 for i, o in vm.items() if o[0] == 'e' and i in m)
    print(json.dumps(out))
    s.delete()


if __name__ == '__main__':
    main()
