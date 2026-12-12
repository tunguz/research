#!/usr/bin/env python3
"""Supplementary: with the independent encoding (archived lex scheme, B = 11, CaDiCaL 1.9.5),
check (a) the track's 15-core subset is UNSAT, (b) dropping any single core from the full 28 keeps
UNSAT iff that core is outside the 15 (so every UNSAT subset contains the 15 -> unique minimal)."""
import json
import os
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import crosscheck as CC  # noqa: E402
import indep_sat as IS  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

SUB15 = [0, 2, 4, 5, 6, 8, 10, 13, 15, 16, 17, 18, 24, 26, 27]


def run(cores, P=4, B=11):
    cls, vm, E, g1, g2, g3, info = IS.build(P, B, cores, 'archived', verbose=False)
    with Solver(name='cadical195', bootstrap_with=cls) as s:
        t = time.time(); r = s.solve(); t = time.time() - t
    return r, round(t, 1)


def main():
    cores = json.load(open(CC.STATE))['cores']
    out = {}
    r = run([cores[k] for k in SUB15])
    out['sub15'] = r
    print('sub15', r, flush=True)
    loo = {}
    for k in range(28):
        r = run([cores[j] for j in range(28) if j != k])
        loo[k] = r
        print('drop', k, r, 'in15' if k in SUB15 else '', flush=True)
    out['leave_one_out'] = loo
    out['consistent'] = all((not loo[k][0]) == (k not in SUB15) for k in range(28))
    print('consistent with unique minimal 15-subset:', out['consistent'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'subset_check_results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
