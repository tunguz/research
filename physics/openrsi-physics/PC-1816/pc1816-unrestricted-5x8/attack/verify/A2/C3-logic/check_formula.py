#!/usr/bin/env python3
"""Adversarial check of claim C3 (4x11 UNSAT re-check).

1. Rebuild the exact formula of cegar_region.py --P 4 --B 11 --lex (graph_sat.build with
   symbreak=False, symbreak.clauses, blocking of CG.images of the 28 cores).
2. Verify that the base formula (all clauses without cardinality-encoding auxiliaries) is
   syntactically invariant under every lex-leader generator (needed for soundness of
   lex-leader symmetry breaking), and that the cardinality clauses only mention group
   variables + fresh auxiliaries (the group-variable set is mapped onto itself).
3. Recompute every core's orbit independently (closure under the generators) and compare
   with CG.images; check the blocking-clause set is closed under the generators.
4. Optionally solve the formula with a named pysat solver (--solver), to cross-check
   the CaDiCaL 1.9.5 verdict with an independent solver code base.

Archived modules are imported read-only (python -B).
"""
import argparse
import itertools
import json
import os
import sys
import time

sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat as GS  # noqa: E402
import symbreak  # noqa: E402
import cegar as CG  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def generators(P):
    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)
    return gens


def word_image(t, s):
    verts = [s((x, t[x])) for x in range(len(t))]
    t2 = [None] * len(t)
    for (y, j) in verts:
        assert t2[y] is None
        t2[y] = j
    return tuple(t2)


def map_obj(obj, s):
    tag = obj[0]
    if tag == 'e':
        u, v = s(obj[1]), s(obj[2])
        return ('e', min(u, v), max(u, v))
    if tag == 'g1':
        return ('g1', s(obj[1]))
    if tag == 'g2':
        u, v = s(obj[1]), s(obj[2])
        return ('g2', min(u, v), max(u, v))
    if tag == 'g3':
        return ('g3',) + tuple(sorted(s(q) for q in obj[1:]))
    if tag == 's':
        return ('s', s(obj[1]))
    if tag == 'c':
        return ('c', word_image(obj[1], s), s(obj[2]))
    if tag == 'd':
        return ('d', word_image(obj[1], s), tuple(sorted(s(q) for q in obj[2])))
    raise KeyError(obj)


def build_all(P, B, cores_file):
    cnf, ids, V, cross = GS.build(P, B, None, True, False)   # exactly as cegar_region.py with --lex
    base = [list(c) for c in cnf.clauses]
    ntop_base = ids.top

    def ev(u, v):
        u, v = CG.canon((u, v))
        return ids.id(('e', u, v))

    lex = symbreak.clauses(P, ev, ids)
    cores = json.load(open(cores_file))['cores']
    block = []
    orbits = []
    for C in cores:
        imgs = CG.images([tuple(map(tuple, e)) for e in C], P)
        orbits.append(imgs)
        for img in imgs:
            block.append([-ev(u, v) for u, v in img])
    return cnf, ids, V, cross, base, ntop_base, lex, block, cores, orbits, ev


def check_symmetry(P, ids, base):
    id2obj = dict(ids.id2obj)
    named = [c for c in base if all(abs(l) in id2obj for l in c)]
    aux = [c for c in base if not all(abs(l) in id2obj for l in c)]
    obj2id = dict(ids.obj2id)
    clause_set = {frozenset(c) for c in named}
    res = {'n_base': len(base), 'n_named': len(named), 'n_aux_clauses': len(aux),
           'n_named_distinct': len(clause_set), 'generators': []}
    for k, m in enumerate(generators(P)):
        s = (lambda m: (lambda w: m.get(w, w)))(m)
        bad = 0
        for c in named:
            c2 = []
            for l in c:
                o = map_obj(id2obj[abs(l)], s)
                c2.append(obj2id[o] if l > 0 else -obj2id[o])
            if frozenset(c2) not in clause_set:
                bad += 1
        res['generators'].append({'k': k, 'missing_images': bad})
    # cardinality clauses: named literals must all be group variables (positive or negative)
    group_ids = {i for o, i in obj2id.items() if o[0] in ('g1', 'g2', 'g3')}
    named_in_aux = {abs(l) for c in aux for l in c if abs(l) in id2obj}
    res['card_named_vars_subset_of_groups'] = named_in_aux <= group_ids
    res['card_named_vars_equal_groups'] = named_in_aux == group_ids
    res['n_groups'] = len(group_ids)
    return res


def check_orbits(P, cores, orbits):
    gens = generators(P)
    out = []
    for k, (C, imgs) in enumerate(zip(cores, orbits)):
        start = frozenset(CG.canon((tuple(u), tuple(v))) for u, v in C)
        seen = {start}
        frontier = [start]
        while frontier:
            nxt = []
            for E in frontier:
                for m in gens:
                    s = (lambda m: (lambda w: m.get(w, w)))(m)
                    E2 = frozenset(CG.canon((s(u), s(v))) for u, v in E)
                    if E2 not in seen:
                        seen.add(E2)
                        nxt.append(E2)
            frontier = nxt
        out.append({'core': k, 'n_images_CG': len(imgs), 'n_orbit_closure': len(seen),
                    'equal': seen == set(imgs)})
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cores', default=os.path.join(ROOT, 'attack/verify/A2/C3-logic/initial_copy_untouched.json'))
    ap.add_argument('--solver', default='')
    ap.add_argument('--checks', action='store_true')
    ap.add_argument('--no-lex', action='store_true', help='drop lex-leader clauses (solve base + blocking only)')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    P, B = 4, 11
    t0 = time.time()
    cnf, ids, V, cross, base, ntop, lex, block, cores, orbits, ev = build_all(P, B, a.cores)
    rep = {'P': P, 'B': B, 'build_s': time.time() - t0, 'n_base': len(base), 'n_lex': len(lex),
           'n_block': len(block), 'n_cores': len(cores), 'n_edge_vars': len(cross)}
    print(json.dumps(rep), flush=True)
    if a.checks:
        t1 = time.time()
        rep['symmetry'] = check_symmetry(P, ids, base)
        rep['orbits'] = check_orbits(P, cores, orbits)
        rep['orbits_all_equal'] = all(o['equal'] for o in rep['orbits'])
        rep['sum_images'] = sum(o['n_images_CG'] for o in rep['orbits'])
        rep['checks_s'] = time.time() - t1
        print(json.dumps({k: rep[k] for k in ('symmetry', 'orbits_all_equal', 'sum_images', 'checks_s')}), flush=True)
    if a.solver:
        clauses = base + ([] if a.no_lex else lex) + block
        t1 = time.time()
        with Solver(name=a.solver, bootstrap_with=clauses) as s:
            r = s.solve()
            rep['solver'] = a.solver
            rep['no_lex'] = a.no_lex
            rep['result'] = 'SAT' if r else 'UNSAT'
            rep['solve_s'] = time.time() - t1
            if r:
                model = s.get_model()
                edges, groups = GS.decode(model, ids, V, cross)
                rep['model_edges'] = edges
                rep['model_groups'] = groups
        print(json.dumps({k: rep[k] for k in ('solver', 'no_lex', 'result', 'solve_s')}), flush=True)
    json.dump(rep, open(a.out, 'w'), default=list, indent=1)


if __name__ == '__main__':
    main()
