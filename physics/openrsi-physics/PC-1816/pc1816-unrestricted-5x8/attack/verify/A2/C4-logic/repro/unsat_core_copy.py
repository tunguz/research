#!/usr/bin/env python3
"""Which learned cores does the 4x11 UNSAT verdict depend on?

Same SAT model as cegar_region.py (graph_sat rules 1-3, steered-basis Bob groups,
B groups, lex-leader symmetry breaking); every core's blocking clauses (all
relabellings) are guarded by a selector literal.  Starting from the solver's
failed-assumption set, a deletion filter yields a minimal subset of cores whose
blocking alone keeps the model UNSAT (minimal w.r.t. single deletions; each test
is a plain CaDiCaL solve under assumptions; the result is a valid UNSAT subset).
Usage: python -B unsat_core.py results/P4B11_region_state.json [P B limit_s [last=i,j,... [tag]]]
  last=...: cores tried for deletion LAST (e.g. the exactly certified ones), so that the
  filter preferentially removes the others.
"""
import json
import os
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.normpath(os.path.join(HERE, '../../../../../nonmax'))
sys.dont_write_bytecode = True
sys.path.insert(0, NONMAX)
import cegar as CG  # noqa: E402
import graph_sat as GS  # noqa: E402
import symbreak  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def main():
    st = json.load(open(sys.argv[1]))
    P = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    B = int(sys.argv[3]) if len(sys.argv) > 3 else 11
    limit = float(sys.argv[4]) if len(sys.argv) > 4 else 120.0
    last = [int(x) for x in sys.argv[5].split('=')[1].split(',')] if len(sys.argv) > 5 else []
    tag = sys.argv[6] if len(sys.argv) > 6 else ''
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((u, v))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(P, ev, ids):
        s.add_clause(c)
    sel = []
    for k, C in enumerate(st['cores']):
        lit = ids.id(('sel', k))
        sel.append(lit)
        for img in CG.images([tuple(map(tuple, e)) for e in C], P):
            s.add_clause([-lit] + [-ev(u, v) for u, v in img])

    def run(assume):
        # CaDiCaL (pysat) has no interruptible solve: plain solve under assumptions; the
        # run is watched externally (limit_s is recorded but not enforced).
        t = time.time()
        r = s.solve(assumptions=assume)
        return r, time.time() - t

    r, dt = run(sel)
    print(f'all {len(sel)} cores: {"SAT" if r else ("UNSAT" if r is False else "TIMEOUT")} ({dt:.1f}s)', flush=True)
    assert r is False
    core = sorted(sel.index(l) for l in s.get_core())
    print(f'failed-assumption set: {len(core)} cores {core}', flush=True)
    keep = list(core)
    log = []
    order = [k for k in core if k not in last] + [k for k in core if k in last]
    for k in order:
        trial = [x for x in keep if x != k]
        r, dt = run([sel[x] for x in trial])
        verdict = 'SAT' if r else ('UNSAT' if r is False else 'TIMEOUT')
        log.append({'drop': k, 'result': verdict, 'seconds': round(dt, 1)})
        print(f'  without core {k}: {verdict} ({dt:.1f}s)', flush=True)
        if r is False:
            keep = sorted(sel.index(l) for l in s.get_core() if l in [sel[x] for x in trial])
    print(f'minimal UNSAT subset: {len(keep)} cores {keep}', flush=True)
    out = os.path.join(HERE, 'results', f'P4B11_unsat_subset{tag}.json')
    json.dump({'state': os.path.relpath(sys.argv[1], HERE), 'P': P, 'B': B, 'deletion_order': order,
               'failed_assumption_set': core, 'minimal_subset': keep, 'deletion_log': log,
               'cores': [st['cores'][k] for k in keep]}, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
