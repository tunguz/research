#!/usr/bin/env python3
"""Positive control of the loop's REALIZABLE branch (never entered in the 5x8 run): realize a random
5-setting configuration with A2's region test, then run cegar5x8.verify (Bob bases from steered states +
check_game) and RR.Problem.describe exactly as the loop does, build the loop's 'found' record and
JSON-save it the same way (default=list).  Also counts classical survivors independently
(words with no edge, which is what T1 groups on every vertex leave)."""
import itertools, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cegar5x8'))
sys.path.insert(1, HERE)
import cegar5x8 as L  # noqa  (sets its own paths; main() not run)
from coverage_checks import build_random  # noqa
import numpy as np  # noqa
from multiprocessing import Pool  # noqa

if __name__ == '__main__':
    rng = np.random.default_rng(7)
    edges, s, _ = build_random(rng)
    P = 5
    ce, Pc, parts = L.CG.compress(edges)
    with Pool(2) as pool:
        tester = L.Tester(pool, 2, 13)
        r = tester.test(ce, Pc, 42, 1200, 3, 6000, seed0=123)
    assert r['ok'], r
    groups = [[(x, i)] for x in range(P) for i in range(3)]
    surv, maxz, minnz, U, lam, bob = L.verify(r['z'], Pc, parts, groups, P, 13)
    desc = L.RR.Problem(Pc, ce, 13).describe(r['z'], ce)
    rec = {'it': 0, 'edges': edges, 'groups': groups, 'z': r['z'].tolist(), 'Pc': Pc, 'parts': parts,
           'survivors': len(surv), 'max_zero': maxz, 'min_nonzero': minnz, 'describe': desc}
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    indep = sum(1 for t in itertools.product(range(3), repeat=P)
                if not any(((y, t[y]) in adj.get((x, t[x]), ())) for x in range(P) for y in range(P) if x != y))
    out = {'n_edges': len(edges), 'true_state': s, 'found_state': desc['amplitudes_s1_1'], 'residual2': r['cost'],
           'loop_survivors': len(surv), 'independent_transversals': indep, 'max_zero': float(maxz),
           'min_nonzero': float(minnz), 'found_record_json_ok': True}
    json.dump({'found': [rec]}, open(os.path.join(HERE, 'realizable_branch_record.json'), 'w'), default=list)
    json.dump(out, open(os.path.join(HERE, 'realizable_branch_control.json'), 'w'), indent=1)
    print(out)
