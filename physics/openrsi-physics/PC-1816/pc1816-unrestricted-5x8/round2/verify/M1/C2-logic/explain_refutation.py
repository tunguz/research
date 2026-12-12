#!/usr/bin/env python3
"""Print the B1-closure derivations used by the 2-leaf expansion refutation of
sat_witness_P5B8_d.json witness 1 (cover graph), without distinct rays, power limit 4."""
import json, os, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))
import exact_engine as E

d = json.load(open(os.path.join(ROOT, 'round2', 'steered', 'exact5x8', 'sat_witness_P5B8_d.json')))
w = d['witnesses'][1]
edges = sorted({(tuple(a), tuple(b)) if tuple(a) < tuple(b) else (tuple(b), tuple(a)) for a, b in w['cover_edges']})
assert [[list(u), list(v)] for u, v in edges] == [[list(u), list(v)] for u, v in sorted({(tuple(a), tuple(b)) for a, b in w['model_edges']})]
P = 5
def show(cl, ids, title):
    print('---', title)
    for i in ids:
        f = cl.facts[i]
        if f['type'] == 'REL':
            s = f"REL {f['a']} {f['b']} m={f['m']}"
        else:
            s = f"PROP {f['a']} = c K^{f['k']} {f['b']}"
        extra = ''
        if f['rule'] == 'perp':
            extra = f" pair={f['pair']} j={f['j']} indep={f['indep']}"
        print(f"  [{i}] {s:40s} by {f['rule']} from {f['premises']}{extra}")
cl = E.Closure(P, edges, False, 4)
c = cl.saturate()
print('base closure contradiction:', c, 'facts', len(cl.facts))
v, wv = (2, 0), (4, 2)
cands = {'t1a': (v, (1, 1), 3), 't1b': ((1, 1), wv, -2), 't2a': (v, (1, 2), 3), 't2b': ((1, 2), wv, -2),
         't0a': (v, (1, 0), 3), 't0b': ((1, 0), wv, -2)}
for k, key in cands.items():
    print(k, key, 'holds' if key in cl.rel else 'not derived')
roots = [cl.rel[key] for key in cands.values() if key in cl.rel]
show(cl, cl.needed(roots), 'derivations of the vanishing factors')
for k in ('t0a', 't0b'):
    cl2 = E.Closure(P, edges, False, 4)
    a, b, m = cands[k]
    cl2.add_rel(a, b, m, 'case', [])
    c2 = cl2.saturate()
    print('branch', k, cands[k], '->', c2)
    show(cl2, cl2.needed(E.contra_roots(c2)), f'branch {k} contradiction derivation')
