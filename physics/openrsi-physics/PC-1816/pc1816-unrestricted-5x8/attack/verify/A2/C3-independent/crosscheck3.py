#!/usr/bin/env python3
"""Third batch of cross-checks.
E. Archived formula (graph_sat lex mode + archived lex + all 28 core orbits) with B = 174
   (no effective group limit): UNSAT as for the independent encoding?
F. Perturbation agreement WITHOUT lex (explains Test D disagreements, which come from lex):
   4-core subset, B = 11, evaluator vs archived(no lex, no served00) vs indep('none').
"""
import json
import os
import random
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import crosscheck as CC  # noqa: E402
import crosscheck2 as C2  # noqa: E402
import indep_sat as IS  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def main():
    P = 4
    rnd = random.Random(4242)
    cores = json.load(open(CC.STATE))['cores']
    G = IS.group_elements(P)
    report = {}
    clsA, evA, gvA, nA = C2.archived_formula_lexmode(P, 174, cores, True)
    with Solver(name='cadical195', bootstrap_with=clsA) as s:
        t = time.time(); r = s.solve(); t = time.time() - t
    report['testE_archived_B174'] = {'sat': r, 'seconds': round(t, 1), 'blocking': nA}
    print('Test E', report['testE_archived_B174'], flush=True)

    sub = cores[:4]
    clsA, evA, gvA, nA = C2.archived_formula_lexmode(P, 11, sub, False)
    clsI, evI, gvI, info = CC.indep_formula(P, 11, sub, 'none')
    r = C2.exchange(P, 11, sub, clsA, evA, gvA, clsI, evI, gvI, rnd, 20, G, nperturb=200)
    report['testF_nolex_4cores'] = r
    print('Test F', r, flush=True)
    json.dump(report, open(os.path.join(HERE, 'crosscheck3_results.json'), 'w'), default=str, indent=1)
    print('done', flush=True)


if __name__ == '__main__':
    main()
