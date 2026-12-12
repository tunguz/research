#!/usr/bin/env python3
"""Solve the 4x11 coincident-ray formula WITHOUT the lex-leader clauses (verifier for M2/C1).
Formula = archived CNF file minus every clause that mentions a lex auxiliary variable (the lex clauses
are recomputed with cmodel.lex_clauses on a fresh pool and removed exactly as clause multisets).
If this is UNSAT, the lex-leader soundness argument is not needed for the 4x11 result.
usage: nolex_solve.py CNF_GZ SECONDS OUT_JSON
"""
import gzip
import json
import os
import sys
import threading
import time
from collections import Counter

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, TR)


def main():
    cnf, secs, out = sys.argv[1], float(sys.argv[2]), sys.argv[3]
    import cmodel as M
    from pysat.solvers import Solver
    clauses, pool, info = M.build(4, 11, coinc=True, tri_extra=True, general_t3=True)
    lex = Counter(tuple(sorted(c)) for c in M.lex_clauses(4, pool))
    keep = []
    removed = 0
    with gzip.open(cnf, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            lits = list(map(int, line.split()))[:-1]
            key = tuple(sorted(lits))
            if lex.get(key, 0) > 0:
                lex[key] -= 1
                removed += 1
                continue
            keep.append(lits)
    rec = {'cnf': cnf, 'kept': len(keep), 'removed_lex': removed, 'lex_left_unmatched': sum(lex.values()),
           'limit_s': secs}
    print(json.dumps(rec), flush=True)
    s = Solver(name='cadical195', bootstrap_with=keep)
    t = threading.Timer(secs, s.interrupt)
    t.start()
    t0 = time.time()
    r = s.solve_limited(expect_interrupt=True)
    t.cancel()
    rec['seconds'] = round(time.time() - t0, 1)
    rec['result'] = {True: 'SAT', False: 'UNSAT', None: 'INTERRUPTED'}[r]
    print(json.dumps(rec), flush=True)
    json.dump(rec, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
