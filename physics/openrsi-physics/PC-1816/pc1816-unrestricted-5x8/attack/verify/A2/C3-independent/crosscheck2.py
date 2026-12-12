#!/usr/bin/env python3
"""Follow-up cross-checks (see crosscheck.py for helpers).

A'. Test A repeated with the archived base formula exactly as used in --lex mode
    (graph_sat.build(..., symbreak=False): no 'served[(0,0)]' unit clause).
C.  Threshold in B with all 28 cores (+ archived lex): is the formula UNSAT even for large B?
D.  With a core SUBSET that leaves the B = 11 formula SAT, both formulas' solutions are checked by
    the direct evaluator (including relabelled-core containment) and exchanged by assumptions.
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
import indep_sat as IS  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def archived_formula_lexmode(P, B, cores, lex):
    """graph_sat.build with symbreak=False (as in cegar --lex), optional archived lex clauses."""
    sys.path.insert(1, CC.NONMAX)
    import graph_sat as GS
    import cegar as CG
    import itertools
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    cls = list(cnf.clauses)

    def ev(u, v):
        u, v = CC.cedge(u, v)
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
    evars = {CC.cedge(u, v): ev(u, v) for u, v in cross}
    gvars = {}
    for u in V:
        gvars[(u,)] = ids.id(('g1', u))
    for u, v in cross:
        gvars[(u, v)] = ids.id(('g2', u, v))
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3:
            gvars[T] = ids.id(('g3',) + T)
    return cls, evars, gvars, nimg


def exchange(P, B, cores, clsA, evA, gvA, clsI, evI, gvI, rnd, nsol, G, nperturb=0):
    sA = Solver(name='cadical195', bootstrap_with=clsA)
    sI = Solver(name='cadical195', bootstrap_with=clsI)
    solsA = CC.sample_solutions(sA, evA, nsol, rnd)
    solsI = CC.sample_solutions(sI, evI, nsol, rnd)
    bad = []
    for m in solsA:
        ed, gr = CC.decode(m, evA, gvA)
        ok, why = CC.evaluate(P, B, ed, gr, cores, G)
        ok2 = sI.solve(assumptions=CC.assumptions_for(ed, gr, evI, gvI))
        if not (ok and ok2):
            bad.append(('A->I', why, ok2))
    for m in solsI:
        ed, gr = CC.decode(m, evI, gvI)
        ok, why = CC.evaluate(P, B, ed, gr, cores, G)
        ok2 = sA.solve(assumptions=CC.assumptions_for(ed, gr, evA, gvA))
        if not (ok and ok2):
            bad.append(('I->A', why, ok2))
    neg = 0
    negbad = []
    for m in solsI[:max(1, nperturb // 10)] if nperturb else []:
        ed, gr = CC.decode(m, evI, gvI)
        for trial in range(10):
            ed2, gr2 = list(ed), list(gr)
            r = rnd.random()
            if r < 0.5 and ed2:
                ed2.remove(rnd.choice(ed2))
            elif r < 0.8 and gr2:
                gr2.remove(rnd.choice(gr2))
            else:
                ed2 = sorted(set(ed2 + [rnd.choice(list(evI))]))
            okE, _ = CC.evaluate(P, B, ed2, gr2, cores, G)
            okI = sI.solve(assumptions=CC.assumptions_for(ed2, gr2, evI, gvI))
            okA = sA.solve(assumptions=CC.assumptions_for(ed2, gr2, evA, gvA))
            neg += 1
            if not (okE == okI == okA):
                negbad.append((okE, okI, okA))
    sA.delete()
    sI.delete()
    return {'archived_solutions': len(solsA), 'indep_solutions': len(solsI), 'mismatches': bad,
            'perturbations': neg, 'perturbation_disagreements': negbad}


def main():
    P = 4
    rnd = random.Random(777)
    cores = json.load(open(CC.STATE))['cores']
    G = IS.group_elements(P)
    report = {}
    which = sys.argv[1] if len(sys.argv) > 1 else 'ACD'

    if 'A' in which:
        t0 = time.time()
        clsA, evA, gvA, _ = archived_formula_lexmode(P, 11, [], False)
        clsI, evI, gvI, _ = CC.indep_formula(P, 11, [], 'none')
        r = exchange(P, 11, [], clsA, evA, gvA, clsI, evI, gvI, rnd, 60, G, nperturb=400)
        r['seconds'] = round(time.time() - t0, 1)
        report['testA_prime'] = r
        print('Test A\'', r, flush=True)

    if 'C' in which:
        resC = {}
        for B in (20, 174):
            clsI, evI, gvI, info = CC.indep_formula(P, B, cores, 'archived')
            with Solver(name='cadical195', bootstrap_with=clsI) as s:
                t = time.time(); rI = s.solve(); t = time.time() - t
            resC[B] = {'indep': rI, 'seconds': round(t, 1)}
            print('Test C', B, resC[B], flush=True)
        report['testC'] = resC

    if 'D' in which:
        resD = {}
        for nk in (4, 8, 12):
            sub = cores[:nk]
            clsA, evA, gvA, nA = archived_formula_lexmode(P, 11, sub, True)
            clsI, evI, gvI, info = CC.indep_formula(P, 11, sub, 'archived')
            with Solver(name='cadical195', bootstrap_with=clsA) as sA:
                rA = sA.solve()
            with Solver(name='cadical195', bootstrap_with=clsI) as sI:
                rI = sI.solve()
            ent = {'archived': rA, 'indep': rI, 'nimg_archived': nA,
                   'nimg_indep': info['counts']['core_blocking']}
            if rA and rI:
                ent.update(exchange(P, 11, sub, clsA, evA, gvA, clsI, evI, gvI, rnd, 15, G, nperturb=60))
            resD[nk] = ent
            print('Test D', nk, ent, flush=True)
        report['testD'] = resD

    json.dump(report, open(os.path.join(HERE, f'crosscheck2_results_{which}.json'), 'w'), default=str, indent=1)
    print('done', flush=True)


if __name__ == '__main__':
    main()
