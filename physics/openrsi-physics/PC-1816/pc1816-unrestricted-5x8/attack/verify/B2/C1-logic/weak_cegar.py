#!/usr/bin/env python3
"""Informative extension (NOT part of claim C1): exact-only CEGAR on the WEAKER 4x11 model in which the
C4-free clauses are replaced by their distinct-ray-free part (C4 with both diagonals inside settings) plus
K4-free.  Starts from the 25 certified B2 cores.  Blocks only combinatorial certificates without distinct
rays (each re-checked by my_cert_check.check).  Stops at UNSAT, at the first candidate without such a
certificate, or at the time cap.  Checkpoints weak_cegar_state.json."""
import itertools, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax')); sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))
sys.path.insert(0, HERE)
import graph_sat as GS, symbreak, cegar as CG
import exact_engine as E
from pysat.solvers import Solver
from my_resolve import orbit
from my_cert_check import check
CAP = float(sys.argv[1]) if len(sys.argv) > 1 else 540
T0 = time.time()
st = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
P, B = 4, 11
cnf, pool, V, cross = GS.build(P, B, None, True, False)
def ev(u, v):
    if u > v: u, v = v, u
    return pool.id(('e', u, v))
c4_all, c4_valid = set(), set()
for quad in itertools.combinations(V, 4):
    a, b, c, d = quad
    for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
        p, q, r, s = cyc
        pairs = [(p, q), (q, r), (r, s), (s, p)]
        if all(x[0] != y[0] for x, y in pairs):
            cl = frozenset(-ev(x, y) for x, y in pairs)
            c4_all.add(cl)
            if p[0] == r[0] and q[0] == s[0]:
                c4_valid.add(cl)
k4 = [[-ev(x, y) for x, y in itertools.combinations(q, 2)] for q in itertools.combinations(V, 4) if len({w[0] for w in q}) == 4]
solver = Solver(name='cadical195', bootstrap_with=[list(c) for c in cnf.clauses if frozenset(c) not in c4_all or frozenset(c) in c4_valid])
for c in k4 + symbreak.clauses(P, ev, pool):
    solver.add_clause(c)
def block(C):
    n = 0
    for img in orbit(C, P):
        solver.add_clause([-ev(*sorted(tuple(e))) for e in img]); n += 1
    return n
cores = [[(tuple(u), tuple(v)) for u, v in C] for C in st['cores']]
for C in cores:
    block(C)
state = {'model': 'graph_sat(4,11,None,True,False) minus C4 clauses with a cross-setting diagonal, plus K4-free, plus lex',
         'start_cores': len(cores), 'new_cores': [], 'result': None}
def save():
    state['elapsed'] = round(time.time() - T0, 1)
    json.dump(state, open(os.path.join(HERE, 'weak_cegar_state.json'), 'w'))
def comb(S):
    c, _ = E.certify_combinatorial(P, sorted({CG.canon(e) for e in S}), False)
    return c
it = 0
while True:
    if time.time() - T0 > CAP:
        state['result'] = 'time cap'; break
    if not solver.solve():
        state['result'] = 'UNSAT'; break
    edges, groups = GS.decode(solver.get_model(), pool, V, cross)
    S = sorted({CG.canon(e) for e in CG.minimize(edges, groups, P)})
    if comb(S) is None:
        state['result'] = 'candidate without distinct-ray-free combinatorial certificate'
        state['stuck_candidate'] = {'edges': [[list(u), list(v)] for u, v in S], 'groups': groups}
        break
    cur = list(S)
    for e in list(cur):
        trial = [f for f in cur if f != e]
        if comb(trial) is not None:
            cur = trial
    cert = comb(cur)
    check(json.loads(json.dumps(cert)), [[list(u), list(v)] for u, v in cur])
    n = block(cur)
    state['new_cores'].append({'it': it, 'edges': [[list(u), list(v)] for u, v in cur], 'settings': len({w[0] for e in cur for w in e}), 'images': n})
    print(f'[{time.time()-T0:6.0f}s] it {it}: cand {len(S)} -> core {len(cur)} edges, {n} images', flush=True)
    it += 1
    save()
save()
print('RESULT', state['result'], len(state['new_cores']), 'new cores', round(time.time() - T0, 1), 's', flush=True)
