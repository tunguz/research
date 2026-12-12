#!/usr/bin/env python3
"""Sanity checks of my encoding (verifier M1/C1):
 (1) without the closure (only rule2 + C4' + coverage) the formula should be SAT -> the closure does the work;
 (2) the coverage clauses agree with a direct brute-force evaluation of the T1/T2/T3 exclusion rule
     (B = infinity, cross-setting adjacency only; with --sameset also same-setting adjacency) on random edge sets."""
import itertools, json, random, sys
sys.argv = [sys.argv[0]] + sys.argv[1:]
import my_enc
from pysat.solvers import Solver

def ids_cnf(S, names):
    ids = {}
    vid = lambda k: ids.setdefault(k, len(ids) + 1)
    cnf = []
    for n in names:
        for cl in S.get(n, ()):
            cnf.append([s * vid(k) for s, k in cl])
    return cnf, ids

out = {}
for P in (3, 4):
    S = my_enc.build_semantic(P)
    cnf, ids = ids_cnf(S, ['rule2', 'c4', 'tdef', 'cover'])
    with Solver(name='cadical195', bootstrap_with=cnf) as s:
        r = s.solve()
        m = set(l for l in s.get_model() if l > 0) if r else set()
    edges = sorted(k for k, v in ids.items() if k[0] == 'R' and v in m)
    out[f'P{P}_no_closure'] = {'result': 'SAT' if r else 'UNSAT', 'n_true_edges_or_R': len(edges)}
    print(P, 'no closure:', out[f'P{P}_no_closure'], flush=True)

def direct_covered(P, E, sameset=False):
    """E: set of frozenset({u,v}) orthogonal pairs. Word excluded by some steered-basis Bob setting?"""
    V = [(x, i) for x in range(P) for i in range(3)]
    adj = lambda a, b: frozenset((a, b)) in E
    bases = []
    for u in V:
        bases.append(('T1', (u,)))
    for u, v in itertools.combinations(V, 2):
        if adj(u, v) and (sameset or u[0] != v[0]):
            bases.append(('T2', (u, v)))
    for T in itertools.combinations(V, 3):
        if (sameset or len({t[0] for t in T}) == 3) and all(adj(a, b) for a, b in itertools.combinations(T, 2)):
            bases.append(('T3', T))
    unc = 0
    for word in itertools.product(range(3), repeat=P):
        W = [(x, word[x]) for x in range(P)]
        ok = False
        for typ, B in bases:
            # Bob vectors: steered rays in B (zero with their neighbours) + generic completion vectors
            # (zero exactly with the rays of B themselves; no coincidences in this combinatorial test)
            conds = []
            for b in B:
                conds.append(any(adj(b, w) for w in W if w != b))
            if typ in ('T1', 'T2'):
                conds.append(any(w in B for w in W))
            if all(conds):
                ok = True
                break
        if not ok:
            unc += 1
    return unc == 0

rnd = random.Random(3)
for sameset in (False, True):
    my_enc.SAMESET = sameset
    for P in (3, 4):
        S = my_enc.build_semantic(P)
        cnf, ids = ids_cnf(S, ['tdef', 'cover'])
        V = [(x, i) for x in range(P) for i in range(3)]
        pairs = [(a, b) for a, b in itertools.combinations(V, 2) if (sameset or a[0] != b[0])]
        agree = 0; tot = 0; ncov = 0
        for trial in range(150 if P == 3 else 60):
            p = rnd.choice([0.15, 0.25, 0.35, 0.5, 0.7])
            E = set(frozenset(pr) for pr in pairs if rnd.random() < p)
            assum = []
            for a, b in itertools.combinations(V, 2):
                k = my_enc.canonR(a, b, 0)
                if k in ids:
                    assum.append(ids[k] if frozenset((a, b)) in E else -ids[k])
            with Solver(name='minisat22', bootstrap_with=cnf) as s:
                sat = s.solve(assumptions=assum)
            d = direct_covered(P, E, sameset)
            tot += 1; agree += (sat == d); ncov += d
        out[f'coverage_vs_direct_P{P}_sameset{int(sameset)}'] = {'agree': agree, 'total': tot, 'covered_instances': ncov}
        print(P, sameset, out[f'coverage_vs_direct_P{P}_sameset{int(sameset)}'], flush=True)
json.dump(out, open('sanity.json', 'w'), indent=1)
