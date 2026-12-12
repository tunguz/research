#!/usr/bin/env python3
"""Print the step-verified proof (independent closure) of a core in readable form."""
import json, sys
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A3/C2-logic')
import indep_check as I

def name(v): return 'ABCDE'[v[0]] + str(v[1])
def fs(f):
    k, a, b, z = f
    if k == 'O': return f'{name(a)}^* K^{z} {name(b)} = 0'
    if k == 'P': return f'{name(a)} ~ K^{z} {name(b)}'
    return f'distinct({name(a)},{name(b)})'

st = json.load(open(sys.argv[1])); idx = int(sys.argv[2]); distinct = sys.argv[3] == 'distinct'
C = st['cores'][idx]
print('core', idx, 'edges:', ' '.join(name(tuple(u)) + name(tuple(v)) for u, v in C))
contra, just, order = I.closure(5, C, 6, distinct)
print('verify:', I.verify_proof(contra, just, order, 5, C, distinct))
need = []
def rec(f):
    if f in need or f[0] == 'DISTINCT': return
    for q in just[f][1]: rec(q)
    need.append(f)
for f in contra[1]: rec(f)
for f in need:
    r, prem = just[f]
    if r in ('HSET', 'HEDGE', 'HREFL', 'SYM', 'INV'): 
        if r in ('HEDGE',): print(f'  [{r}] {fs(f)}')
        continue
    print(f'  [{r}] {fs(f)}   <=  ' + ' ; '.join(fs(q) for q in prem))
print('CONTRADICTION', contra[0], ' ; '.join(fs(q) for q in contra[1]))
