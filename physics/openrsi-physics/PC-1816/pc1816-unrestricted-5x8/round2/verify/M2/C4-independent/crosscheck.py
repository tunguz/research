#!/usr/bin/env python3
"""Cross-checks of the branch-and-bound in enum_p3.py.
(a) brute force over ALL atom subsets for every orbit representative with <= 19 atoms
    (with and without rule R1', so both positive and negative instances are exercised);
(b) an independent SAT formulation (own CNF, pysat) for C = {} with and without the core."""
import itertools, json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import enum_p3 as M
from pysat.solvers import Solver

out = {'brute_force': [], 'sat_C_empty': {}}
parts = M.partitions()
reps = sorted({M.canon(p) for p in parts})          # all 2971 partitions (no Q5), orbit reps
t0 = time.time()
for part in reps:
    for use_r1 in (True, False):
        inst = M.Instance(part, use_core=True, use_r1=use_r1, use_r3=False)
        n = len(inst.atoms)
        if n > 19:
            continue
        found = 0
        for mask in range(1 << n):
            E = 0
            for k in range(n):
                if mask >> k & 1:
                    E |= inst.atoms[k]
            if any(f & E == f for f in inst.forb):
                continue
            if inst.covers(E):
                found += 1
        inst2 = M.Instance(part, use_core=True, use_r1=use_r1, use_r3=False)
        bb = len(inst2.search(max_solutions=1))
        out['brute_force'].append({'classes': [list(b) for b in part if len(b) > 1], 'use_r1': use_r1,
                                   'atoms': n, 'brute_covering_subsets': found, 'bb_found': bb,
                                   'agree': (found > 0) == (bb > 0)})
        print(out['brute_force'][-1], f'{time.time()-t0:.1f}s', flush=True)

# (b) own SAT formulation for C = {} (vertices are their own classes)
def sat_check(use_core):
    ev = {k: k + 1 for k in range(M.NP)}
    nxt = [M.NP + 1]
    def new():
        nxt[0] += 1
        return nxt[0] - 1
    cls = []
    forb = list(M.R2SETS) + [m for m, _ in M.CYCLES] + [m for m, _ in M.HEXES]
    if use_core:
        forb += M.CORE_IMAGES
    for f in forb:
        cls.append([-ev[k] for k in M.bits(f)])
    tri = [T for T in itertools.combinations(range(9), 3) if len({M.S[v] for v in T}) == 3]
    for W in M.WORDS:
        opts = []
        for a, b in itertools.combinations(W, 2):
            opts.append(ev[M.PID[(a, b)]])
        for T in tri:
            if set(T) & set(W):
                continue
            d = new()
            opts.append(d)
            for a, b in itertools.combinations(T, 2):
                cls.append([-d, ev[M.PID[(a, b)]]])
            for q in T:
                cls.append([-d] + [ev[M.PID[(q, w)]] for w in W if M.S[w] != M.S[q]])
        cls.append(opts)
    res = {}
    for name in ('cadical195', 'glucose4', 'minisat22'):
        with Solver(name=name, bootstrap_with=cls) as s:
            sat = s.solve()
            res[name] = 'SAT' if sat else 'UNSAT'
            if sat and name == 'cadical195':
                model = set(l for l in s.get_model() if l > 0)
                E = sum(1 << k for k in range(M.NP) if ev[k] in model)
                inst = M.Instance(tuple((v,) for v in range(9)), use_core=False)
                res['model_covers_class_semantics'] = inst.covers(E)
                res['model_contains_core'] = any(f & E == f for f in M.CORE_IMAGES)
    res['clauses'] = len(cls)
    return res

out['sat_C_empty']['with_core'] = sat_check(True)
out['sat_C_empty']['without_core'] = sat_check(False)
out['all_brute_force_agree'] = all(r['agree'] for r in out['brute_force'])
print(json.dumps(out['sat_C_empty'], indent=1), 'all agree:', out['all_brute_force_agree'])
json.dump(out, open('crosscheck.json', 'w'), indent=1)
