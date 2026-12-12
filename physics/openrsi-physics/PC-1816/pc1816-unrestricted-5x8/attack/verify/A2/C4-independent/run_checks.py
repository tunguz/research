#!/usr/bin/env python3
"""Driver for the independent C4 verification (one configuration per process).

  python -B run_checks.py unsat SUBSET_TAG --sym lex --solver cadical195 --card tot
        SUBSET_TAG: 'claim15' (the claimed minimal subset) or 'all28'
  python -B run_checks.py essential --sym none --solver cadical195 --card seq
        for each k of the claimed 15: SAT with all 27 other cores blocked?  The SAT model is
        decoded and checked combinatorially (rules, <=B groups, coverage of all words, and no
        image of any of the 27 blocked cores), and we record which image of core k it contains.
Outputs JSON into results/.
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_sat as IS  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

STATE = os.path.normpath(os.path.join(HERE, '../../../state/cores/results/P4B11_region_state.json'))
ARCHIVED = os.path.normpath(os.path.join(HERE, '../../../../nonmax/results/cegar_P4B11_state.json'))
CLAIM15 = [0, 2, 4, 5, 6, 8, 10, 13, 15, 16, 17, 18, 24, 26, 27]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode')
    ap.add_argument('tag', nargs='?', default='claim15')
    ap.add_argument('--sym', default='none')
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--card', default='tot')
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--drop', default='', help='unsat mode: comma list of cores to drop from the subset')
    a = ap.parse_args()
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    cores = IS.load_cores(ARCHIVED)
    cores2 = IS.load_cores(STATE)
    assert [sorted(map(sorted, c)) for c in cores] == [sorted(map(sorted, c)) for c in cores2], 'state != archived'
    G = IS.group_elements(a.P)
    t0 = time.time()
    orbits = [IS.orbit(C, G) for C in cores]
    t_orb = time.time() - t0
    M = IS.Model(a.P, a.B, card=a.card, sym=a.sym)
    info = {'mode': a.mode, 'tag': a.tag, 'sym': a.sym, 'solver': a.solver, 'card': a.card, 'P': a.P, 'B': a.B,
            'n_vars_base': M.pool.top, 'n_clauses_base': len(M.cl), 'n_C4_clauses': M.n_c4,
            'orbit_sizes': [len(o) for o in orbits], 'orbit_seconds': round(t_orb, 1)}
    if a.mode == 'unsat':
        subset = CLAIM15 if a.tag == 'claim15' else list(range(len(cores)))
        drop = [int(x) for x in a.drop.split(',') if x]
        subset = [k for k in subset if k not in drop]
        nblk = sum(M.block_orbit(orbits[k]) for k in subset)
        info.update({'subset': subset, 'n_blocking_clauses': nblk})
        s = Solver(name=a.solver, bootstrap_with=M.cl)
        t1 = time.time()
        r = s.solve()
        info.update({'result': 'SAT' if r else 'UNSAT', 'solve_seconds': round(time.time() - t1, 2)})
        if r:
            edges, groups = IS.decode(s.get_model(), M)
            info['violations'] = IS.check_solution(a.P, a.B, edges, groups,
                                                   {k: orbits[k] for k in subset})
            info['edges'] = edges
            info['groups'] = groups
        s.delete()
        name = f'unsat_{a.tag}{"_drop" + "-".join(map(str, drop)) if drop else ""}_{a.sym}_{a.solver}_{a.card}.json'
    elif a.mode == 'essential':
        sel = []
        for k in range(len(cores)):
            lit = M.pool.id(('SEL', k))
            sel.append(lit)
            M.block_orbit(orbits[k], guard=lit)
        s = Solver(name=a.solver, bootstrap_with=M.cl)
        res = {}
        for k in CLAIM15:
            t1 = time.time()
            r = s.solve(assumptions=[sel[j] for j in range(len(cores)) if j != k])
            ent = {'result': 'SAT' if r else 'UNSAT', 'solve_seconds': round(time.time() - t1, 2)}
            if r:
                edges, groups = IS.decode(s.get_model(), M)
                viol = IS.check_solution(a.P, a.B, edges, groups,
                                         {j: orbits[j] for j in range(len(cores)) if j != k})
                Ef = frozenset(edges)
                contains_k = [sorted(img) for img in orbits[k] if img <= Ef]
                ent.update({'violations': viol, 'n_edges': len(edges), 'n_groups': len(groups),
                            'edges': edges, 'groups': groups,
                            'n_images_of_k_contained': len(contains_k),
                            'an_image_of_k': contains_k[0] if contains_k else None})
            res[k] = ent
            print(k, ent['result'], ent['solve_seconds'], 'violations:', ent.get('violations'),
                  'images of k:', ent.get('n_images_of_k_contained'), flush=True)
        info['all_but_k'] = res
        s.delete()
        name = f'essential_{a.sym}_{a.solver}_{a.card}.json'
    else:
        raise SystemExit('unknown mode')
    info['total_seconds'] = round(time.time() - t0, 1)
    json.dump(info, open(os.path.join(HERE, 'results', name), 'w'), indent=1, default=list)
    print(json.dumps({k: v for k, v in info.items() if k not in ('edges', 'groups', 'all_but_k')}, default=list))


if __name__ == '__main__':
    main()
