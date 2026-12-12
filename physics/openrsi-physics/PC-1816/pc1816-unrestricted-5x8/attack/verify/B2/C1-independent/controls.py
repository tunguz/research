#!/usr/bin/env python3
"""Positive controls for my_cnf.py: drop one core of the track's irredundant 20-core subset -> SAT expected.

Satisfiability of base + cores does not depend on the (sound) symmetry breaking, so if the track's
claim 'dropping any one of the 20 makes it SAT' is right, my independently encoded formula
(different lex order/generators, different cardinality encoding) must also be SAT, and every
solution must contain a relabelled image of the dropped core.  Each solution is re-checked
semantically (cover of all 81 words, <= B groups, group edges present, no blocked core image).
"""
import json
import sys
import threading
import time

from pysat.solvers import Solver

import my_cnf as M


def solve_limited(clauses, name, tlimit):
    s = Solver(name=name, bootstrap_with=clauses)
    timer = threading.Timer(tlimit, s.interrupt)
    timer.start()
    t = time.time()
    r = s.solve_limited(expect_interrupt=True)
    timer.cancel()
    model = s.get_model() if r else None
    s.delete()
    return r, model, round(time.time() - t, 1)


def main():
    state, out = sys.argv[1], sys.argv[2]
    tlimit = float(sys.argv[3]) if len(sys.argv) > 3 else 120.0
    allcores = [[tuple(map(tuple, e)) for e in C] for C in json.load(open(state))['cores']]
    minimal = [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24]
    res = []
    for k in minimal:
        keep = [j for j in minimal if j != k]
        cores = [allcores[j] for j in keep]
        clauses, pool, info, cross, groups = M.build(4, 11, cores, 'shuffle', 777, 0, 'totalizer')
        r, model, dt = solve_limited(clauses, 'cadical195', tlimit)
        row = {'dropped': k, 'result': {True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[r], 'seconds': dt}
        if r:
            edges, sel = M.decode(model, pool, cross, groups)
            row['problems'] = M.check_solution(edges, sel, 4, 11, cores)
            es = {frozenset(e) for e in edges}
            row['contains_dropped_core_image'] = any(all(frozenset(e) in es for e in img)
                                                     for img in M.core_images(allcores[k], 4))
            row['n_groups'] = len(sel)
            row['n_edges'] = len(edges)
            row['solution'] = {'edges': edges, 'groups': sel}
        print({x: row[x] for x in row if x != 'solution'}, flush=True)
        res.append(row)
        json.dump(res, open(out, 'w'), indent=1, default=list)


if __name__ == '__main__':
    main()
