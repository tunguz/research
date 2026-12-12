#!/usr/bin/env python3
"""C6 (round 2): own check of the shared lex-leader premise (it is shared by B1's and B2's results).

For graph_sat.build(4, 11, None, True, False): every base clause except the at-most-B sequential
counter must map to a base clause under each symbreak generator (8 adjacent outcome transpositions,
3 adjacent setting transpositions) acting on variable keys; the counter clauses must touch only the
174 Bob-group variables (g1/g2/g3) and auxiliary variables that occur nowhere else, and the set of
Bob-group variables must be mapped onto itself.  Then any model of base+blocks maps to a model (the
counter is a symmetric at-most-11 constraint on the group variables, aux re-chosen), which is what
the lex-leader argument needs together with orbit-closed blocks (checked in r2_cnf_structure.py).
Additionally brute-forces symbreak.lex_leq against <=_lex for short vectors.
"""
import itertools
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    import graph_sat as GS
    import symbreak
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    P, B = 4, 11
    cnf, pool, V, cross = GS.build(P, B, None, True, False)
    cls = [tuple(c) for c in cnf.clauses]
    id2obj = {v: k for k, v in pool.obj2id.items()}
    keyed = set(id2obj)
    gvars = {v for v, k in id2obj.items() if k[0] in ('g1', 'g2', 'g3')}
    # split: clauses with an unkeyed (aux) variable = counter clauses
    counter = [c for c in cls if any(abs(l) not in keyed for l in c)]
    rest = [c for c in cls if all(abs(l) in keyed for l in c)]
    counter_vars_keyed = {abs(l) for c in counter for l in c if abs(l) in keyed}
    aux = {abs(l) for c in counter for l in c if abs(l) not in keyed}
    aux_in_rest = any(abs(l) in aux for c in rest for l in c)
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

    def mapkey(k, m):
        s = lambda w: m.get(w, w)
        t = k[0]
        if t == 'e' or t == 'g2':
            a, b = s(k[1]), s(k[2])
            return (t,) + ((a, b) if a < b else (b, a))
        if t in ('g1', 's'):
            return (t, s(k[1]))
        if t == 'g3':
            return ('g3',) + tuple(sorted(s(w) for w in k[1:]))
        if t == 'c':
            word, u = k[1], k[2]
            nw = [None] * P
            for x in range(P):
                y, j = s((x, word[x]))
                nw[y] = j
            return ('c', tuple(nw), s(u))
        if t == 'd':
            word, T = k[1], k[2]
            nw = [None] * P
            for x in range(P):
                y, j = s((x, word[x]))
                nw[y] = j
            return ('d', tuple(nw), tuple(sorted(s(w) for w in T)))
        raise ValueError(k)

    restset = {frozenset(c) for c in rest}
    out = {'n_clauses': len(cls), 'n_counter': len(counter), 'n_rest': len(rest),
           'n_group_vars': len(gvars), 'counter_keyed_vars_are_exactly_group_vars': counter_vars_keyed == gvars,
           'aux_vars_appear_outside_counter': aux_in_rest, 'key_types': sorted({k[0] for k in pool.obj2id})}
    gen_ok = []
    for m in gens:
        vm = {}
        for v, k in id2obj.items():
            k2 = mapkey(k, m)
            if k2 not in pool.obj2id:
                vm = None
                break
            vm[v] = pool.obj2id[k2]
        if vm is None:
            gen_ok.append('missing key')
            continue
        bij = len(set(vm.values())) == len(vm)
        gmap = {vm[v] for v in gvars} == gvars
        img = {frozenset((vm[abs(l)] if l > 0 else -vm[abs(l)]) for l in c) for c in rest}
        gen_ok.append({'bijective': bij, 'groups_to_groups': gmap, 'rest_invariant': img == restset})
    out['generators'] = gen_ok
    out['all_generators_ok'] = all(isinstance(g, dict) and all(g.values()) for g in gen_ok)

    # semantic check of the counter: at-most-11 over the group variables
    # (spot test: 11 true group vars -> SAT, 12 -> UNSAT, under the counter clauses alone)
    gl = sorted(gvars)
    sp = []
    for kk, n in [(0, 11), (1, 12), (2, 11), (3, 12)]:
        import random
        rng = random.Random(kk)
        on = rng.sample(gl, n)
        assum = [v for v in on] + [-v for v in gl if v not in on]
        with Solver(name='minisat22', bootstrap_with=counter) as s:
            sp.append((n, s.solve(assumptions=assum)))
    out['counter_spot'] = sp

    # brute-force lex_leq on short vectors
    bad = 0
    for n in range(1, 6):
        for xs_v in itertools.product([0, 1], repeat=n):
            for ys_v in itertools.product([0, 1], repeat=n):
                pl = IDPool(start_from=1)
                xs = [pl.id(('x', k)) for k in range(n)]
                ys = [pl.id(('y', k)) for k in range(n)]
                cl = symbreak.lex_leq(xs, ys, pl, 't')
                assum = [xs[k] if xs_v[k] else -xs[k] for k in range(n)] + [ys[k] if ys_v[k] else -ys[k] for k in range(n)]
                with Solver(name='minisat22', bootstrap_with=cl) as s:
                    r = s.solve(assumptions=assum)
                if r != (list(xs_v) <= list(ys_v)):
                    bad += 1
    out['lex_leq_bruteforce_mismatches_n_le_5'] = bad
    print(json.dumps(out, indent=1))
    with open(os.path.join(HERE, 'r2_invariance.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
