#!/usr/bin/env python3
"""Cross-checks of the independent encoding (indep_sat.py) against
  (i)  a direct Python evaluator of the model (rules 1-3, group legality, every word excluded,
       no relabelled core contained, group count), written here from the README semantics;
  (ii) the archived formula nonmax/graph_sat.build (+ nonmax/symbreak lex clauses), imported
       READ-ONLY (run with python -B; sys.dont_write_bytecode) purely as the object being compared.

Tests:
  A. two-way solution exchange on the base formulas (no cores, no lex), P=4, B=11:
     random-assumption solutions of each formula are checked by the evaluator and by assumptions
     on the other formula's edge/group variables.
  B. with all 28 cores + lex, the smallest B that is SAT is found for both formulas; the SAT
     solutions are checked by the evaluator and exchanged.
"""
import itertools
import json
import os
import random
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.normpath(os.path.join(HERE, '../../../../nonmax'))
sys.path.insert(0, HERE)
import indep_sat as IS  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

STATE = os.path.normpath(os.path.join(HERE, '../../../state/cores/results/P4B11_region_state.initial.json'))


def cedge(u, v):
    return (u, v) if u < v else (v, u)


# ---------------- direct evaluator ----------------
def evaluate(P, B, edges, groups, cores, G=None):
    """Return (ok, reason)."""
    V = [(x, i) for x in range(P) for i in range(3)]
    Es = set(cedge(tuple(u), tuple(v)) for u, v in edges)
    for u, v in Es:
        if u[0] == v[0]:
            return False, 'same-setting edge'
    adj = {u: set() for u in V}
    for u, v in Es:
        adj[u].add(v)
        adj[v].add(u)
    # rule 1: any two distinct vertices have at most one common neighbour
    for a, c in itertools.combinations(V, 2):
        if len(adj[a] & adj[c]) >= 2:
            return False, f'C4 {a} {c} {adj[a] & adj[c]}'
    # rule 2
    for u in V:
        for x in range(P):
            if x != u[0] and all((x, i) in adj[u] for i in range(3)):
                return False, 'rule2'
    # rule 3
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            if all(((y, j) in adj[(x, i)]) for i in range(3) for j in range(3) if j != pi[i]):
                return False, 'rule3'
    # groups legal
    gl = [tuple(map(tuple, g)) for g in groups]
    if len(gl) > B:
        return False, f'{len(gl)} groups > {B}'
    for g in gl:
        if len(g) == 2 and cedge(g[0], g[1]) not in Es:
            return False, 'T2 without edge'
        if len(g) == 3:
            if len({q[0] for q in g}) != 3 or any(cedge(p, q) not in Es for p, q in itertools.combinations(g, 2)):
                return False, 'bad T3'
    # coverage, exclusion semantics derived from Bob basis orthogonality
    for t in itertools.product(range(3), repeat=P):
        W = set((x, t[x]) for x in range(P))

        def nb(q):
            return bool(adj[q] & W)

        def excl(g):
            if len(g) == 1:
                return g[0] in W and nb(g[0])
            if len(g) == 2:
                u, v = g
                # basis {s_u, s_v, perp(u,v)}: s_u needs a word vector orthogonal (nbr of u),
                # s_v likewise, perp needs u or v in the word
                return nb(u) and nb(v) and (u in W or v in W)
            return all(nb(q) for q in g)
        if not any(excl(g) for g in gl):
            return False, f'word {t} not excluded'
    # cores
    if cores:
        if G is None:
            G = IS.group_elements(P)
        for k, C in enumerate(cores):
            for img in IS.orbit(C, G):
                if img <= Es:
                    return False, f'contains image of core {k}'
    return True, 'ok'


# ---------------- archived formula (read-only import) ----------------
def archived_formula(P, B, cores, lex):
    sys.path.insert(1, NONMAX)
    import graph_sat as GS
    import cegar as CG
    cnf, ids, V, cross = GS.build(P, B, None, True, not lex)
    cls = list(cnf.clauses)

    def ev(u, v):
        u, v = cedge(u, v)
        return ids.id(('e', u, v))
    if lex:
        import symbreak
        cls += symbreak.clauses(P, ev, ids)
    nimg = 0
    for C in cores:
        imgs = CG.images([tuple(map(tuple, e)) for e in C], P)
        nimg += len(imgs)
        for img in imgs:
            cls.append([-ev(u, v) for u, v in img])
    evars = {cedge(u, v): ev(u, v) for u, v in cross}
    gvars = {}
    for u in V:
        gvars[(u,)] = ids.id(('g1', u))
    for u, v in cross:
        gvars[(u, v)] = ids.id(('g2', u, v))
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3:
            gvars[T] = ids.id(('g3',) + T)
    return cls, evars, gvars, nimg, GS


def indep_formula(P, B, cores, sym):
    cls, vm, E, g1, g2, g3, info = IS.build(P, B, cores, sym, verbose=False)
    gvars = {}
    for u, v in g1.items():
        gvars[(u,)] = v
    for k, v in g2.items():
        gvars[tuple(k)] = v
    for k, v in g3.items():
        gvars[tuple(k)] = v
    return cls, E, gvars, info


def decode(model, evars, gvars):
    ms = set(l for l in model if l > 0)
    edges = sorted(k for k, v in evars.items() if v in ms)
    groups = sorted(k for k, v in gvars.items() if v in ms)
    return edges, groups


def assumptions_for(edges, groups, evars, gvars):
    es, gs = set(edges), set(groups)
    a = [v if k in es else -v for k, v in evars.items()]
    a += [v if k in gs else -v for k, v in gvars.items()]
    return a


def sample_solutions(solver, evars, n, rnd, nfix=8):
    out = []
    keys = list(evars)
    tries = 0
    while len(out) < n and tries < 20 * n:
        tries += 1
        fix = rnd.sample(keys, nfix)
        ass = [evars[k] if rnd.random() < 0.35 else -evars[k] for k in fix]
        if solver.solve(assumptions=ass):
            out.append(solver.get_model())
    return out


def main():
    P = 4
    rnd = random.Random(12345)
    cores = json.load(open(STATE))['cores']
    report = {}
    G = IS.group_elements(P)

    # ---- Test A: base formulas, no cores, no lex, B = 11
    t0 = time.time()
    clsA, evA, gvA, nA, GS = archived_formula(P, 11, [], False)
    clsI, evI, gvI, infoI = indep_formula(P, 11, [], 'none')
    # count archived rule-1 clauses for comparison
    V = [(x, i) for x in range(P) for i in range(3)]
    c4a = set()
    for quad in itertools.combinations(V, 4):
        a, b, c, d = quad
        for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            p, q, r, s = cyc
            prs = [(p, q), (q, r), (r, s), (s, p)]
            if all(x[0] != y[0] for x, y in prs):
                c4a.add(frozenset(cedge(x, y) for x, y in prs))
    report['rule1_count_archived_style'] = len(c4a)
    report['rule1_count_indep'] = infoI['counts']['rule1_C4']
    assert set(evA) == set(evI) and set(gvA) == set(gvI), 'variable universes differ'
    nsol = 40
    sA = Solver(name='cadical195', bootstrap_with=clsA)
    sI = Solver(name='cadical195', bootstrap_with=clsI)
    solsA = sample_solutions(sA, evA, nsol, rnd)
    solsI = sample_solutions(sI, evI, nsol, rnd)
    bad = []
    for m in solsA:
        ed, gr = decode(m, evA, gvA)
        ok, why = evaluate(P, 11, ed, gr, [])
        ok2 = sI.solve(assumptions=assumptions_for(ed, gr, evI, gvI))
        if not (ok and ok2):
            bad.append(('A->I', why, ok2))
    for m in solsI:
        ed, gr = decode(m, evI, gvI)
        ok, why = evaluate(P, 11, ed, gr, [])
        ok2 = sA.solve(assumptions=assumptions_for(ed, gr, evA, gvA))
        if not (ok and ok2):
            bad.append(('I->A', why, ok2))
    # negative direction: evaluator-rejected perturbations must be rejected by both formulas
    neg = 0
    negbad = []
    for m in solsI[:20]:
        ed, gr = decode(m, evI, gvI)
        for trial in range(10):
            ed2 = list(ed)
            gr2 = list(gr)
            r = rnd.random()
            if r < 0.5 and ed2:
                ed2.remove(rnd.choice(ed2))
            elif r < 0.8 and gr2:
                gr2.remove(rnd.choice(gr2))
            else:
                ed2.append(rnd.choice(list(evI)))
                ed2 = sorted(set(ed2))
            okE, _ = evaluate(P, 11, ed2, gr2, [])
            okI = sI.solve(assumptions=assumptions_for(ed2, gr2, evI, gvI))
            okA = sA.solve(assumptions=assumptions_for(ed2, gr2, evA, gvA))
            neg += 1
            if not (okE == okI == okA):
                negbad.append((okE, okI, okA))
    report['testA'] = {'archived_solutions': len(solsA), 'indep_solutions': len(solsI), 'mismatches': bad,
                       'perturbations': neg, 'perturbation_disagreements': negbad,
                       'seconds': round(time.time() - t0, 1)}
    print('Test A', report['testA'], flush=True)
    sA.delete()
    sI.delete()

    # ---- Test B: all 28 cores + lex: smallest SAT B for both formulas
    t0 = time.time()
    resB = {}
    for B in (11, 12, 13):
        clsA, evA, gvA, nA, _ = archived_formula(P, B, cores, True)
        clsI, evI, gvI, infoI = indep_formula(P, B, cores, 'archived')
        with Solver(name='cadical195', bootstrap_with=clsA) as sA, \
                Solver(name='cadical195', bootstrap_with=clsI) as sI:
            ta = time.time(); rA = sA.solve(); ta = time.time() - ta
            ti = time.time(); rI = sI.solve(); ti = time.time() - ti
            ent = {'archived': rA, 'archived_s': round(ta, 1), 'indep': rI, 'indep_s': round(ti, 1),
                   'archived_blocking_clauses': nA, 'indep_blocking_clauses': infoI['counts']['core_blocking']}
            if rI:
                ed, gr = decode(sI.get_model(), evI, gvI)
                ent['indep_solution_eval'] = evaluate(P, B, ed, gr, cores, G)
                ent['indep_solution_in_archived'] = sA.solve(assumptions=assumptions_for(ed, gr, evA, gvA))
                ent['indep_solution'] = {'edges': ed, 'groups': gr}
            if rA:
                ed, gr = decode(sA.get_model(), evA, gvA)
                ent['archived_solution_eval'] = evaluate(P, B, ed, gr, cores, G)
                ent['archived_solution_in_indep'] = sI.solve(assumptions=assumptions_for(ed, gr, evI, gvI))
        resB[B] = ent
        print('Test B', B, {k: v for k, v in ent.items() if not k.endswith('solution')}, flush=True)
        if rA and rI:
            break
    report['testB'] = resB
    report['testB_seconds'] = round(time.time() - t0, 1)
    json.dump(report, open(os.path.join(HERE, 'crosscheck_results.json'), 'w'), default=str, indent=1)
    print('done', flush=True)


if __name__ == '__main__':
    main()
