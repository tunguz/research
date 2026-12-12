#!/usr/bin/env python3
"""(1) Negative controls for indep_sat.check_solution on the saved SAT witnesses:
       - checking a witness for 'all but k' against core k's own orbit must flag it;
       - deleting groups must eventually leave a word uncovered (B-minimal witnesses);
       - an extra edge that creates a C4 / R2 violation must be flagged.
   (2) 'all but k' re-solved WITH the re-implemented lex-leader constraints (claim's model),
       witnesses re-checked combinatorially.
"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_sat as IS  # noqa: E402
import run_checks as RC  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def tup(e):
    return (tuple(e[0]), tuple(e[1]))


def main():
    P, B = 4, 11
    cores = IS.load_cores(RC.ARCHIVED)
    G = IS.group_elements(P)
    orbits = [IS.orbit(C, G) for C in cores]
    ess = json.load(open(os.path.join(HERE, 'results', 'essential_none_cadical195_seq.json')))['all_but_k']
    ctrl = {}
    for k, ent in ess.items():
        k = int(k)
        edges = [tup(e) for e in ent['edges']]
        groups = [tuple(tuple(u) for u in g) for g in ent['groups']]
        r = {}
        v = IS.check_solution(P, B, edges, groups, {k: orbits[k]})
        r['flags_own_core'] = any(x[0] == 'contains image of core' for x in v)
        unc = 0
        for gi in range(len(groups)):
            v2 = IS.check_solution(P, B, edges, groups[:gi] + groups[gi + 1:], {})
            unc += any(x[0] == 'uncovered' for x in v2)
        r['group_deletions_flagged_uncovered'] = f'{unc}/{len(groups)}'
        # add edges one at a time; count how many additions violate R1/R2/R3 per the checker,
        # and cross-check those verdicts against a brute-force C4/degree/hexagon test written inline
        E = set(edges)
        V = [(x, i) for x in range(P) for i in range(3)]
        mism = 0
        nviol = 0
        for u, w in itertools.combinations(V, 2):
            if u[0] == w[0] or (u, w) in E:
                continue
            E2 = E | {(u, w)}
            v3 = IS.check_solution(P, B, sorted(E2), groups, {})
            flagged = any(x[0] in ('C4', 'deg3', 'hex') for x in v3)
            adj = {a: {b for e in E2 for a2, b in (e, e[::-1]) if a2 == a} for a in V}
            c4 = any(b in adj[a] and c in adj[b] and d in adj[c] and a in adj[d]
                     for a, b, c, d in itertools.permutations(V, 4))
            deg = any(all((x, j) in adj[a] for j in range(3)) for a in V for x in range(P) if x != a[0])
            hexa = any(all((y, j) in adj[(x, i)] for i in range(3) for j in range(3) if j != p[i])
                       for x in range(P) for y in range(x + 1, P) for p in itertools.permutations(range(3)))
            truth = c4 or deg or hexa
            mism += (flagged != truth)
            nviol += truth
        r['edge_additions_violating'] = nviol
        r['checker_mismatches'] = mism
        ctrl[k] = r
        print(k, r, flush=True)
    out = {'controls': ctrl}
    # (2) lex model
    M = IS.Model(P, B, card='tot', sym='lex')
    sel = []
    for k in range(len(cores)):
        lit = M.pool.id(('SEL', k))
        sel.append(lit)
        M.block_orbit(orbits[k], guard=lit)
    s = Solver(name='cadical195', bootstrap_with=M.cl)
    lexres = {}
    for k in RC.CLAIM15:
        t = time.time()
        r = s.solve(assumptions=[sel[j] for j in range(len(cores)) if j != k])
        ent = {'result': 'SAT' if r else 'UNSAT', 'seconds': round(time.time() - t, 2)}
        if r:
            edges, groups = IS.decode(s.get_model(), M)
            ent['violations'] = IS.check_solution(P, B, edges, groups,
                                                  {j: orbits[j] for j in range(len(cores)) if j != k})
        lexres[k] = ent
        print('lex all-but', k, ent, flush=True)
    r = s.solve(assumptions=sel)
    lexres['all28'] = 'SAT' if r else 'UNSAT'
    print('lex all 28:', lexres['all28'], flush=True)
    out['lex_all_but_k'] = lexres
    json.dump(out, open(os.path.join(HERE, 'results', 'controls.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
