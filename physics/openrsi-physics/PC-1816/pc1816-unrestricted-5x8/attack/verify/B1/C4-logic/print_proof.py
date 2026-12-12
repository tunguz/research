#!/usr/bin/env python3
"""Print the derivation (from indep_closure) of the contradiction for one core."""
import json, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import indep_closure as ic
P, path, idx, mode = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), sys.argv[4]
core = json.load(open(path))['cores'][idx]
print('edges:', [tuple(map(tuple, e)) for e in core])
c, O, Pa, _ = ic.closure(P, core, 4, mode == 'distinct')
print('contradiction:', c)
if c[0] == 'POS':
    lines = ic.proof_tree('P', (c[1], c[2], c[3]), O, Pa) + ic.proof_tree('O', (c[1], c[2], c[4]), O, Pa)
else:
    lines = ic.proof_tree('P', (c[1], c[2], 0), O, Pa)
seen = set()
nm = lambda v: 'ABCDEF'[v[0]] + str(v[1])
for kind, key, why in lines:
    if (kind, key) in seen: continue
    seen.add((kind, key))
    a, b, e = key
    if why[0] in ('axiom', 'sym', 'inv', 'axiom-setting'): continue
    s = (f'{nm(a)}^* K^{e} {nm(b)} = 0' if kind == 'O' else f'{nm(a)} ~ K^{e} {nm(b)}')
    if why[0] == 'axiom-edge': print('  edge   ', s); continue
    if why[0] == 'TR': print('  TR     ', s, '   from', nm(why[1][0]), '~K^%d' % why[1][2], nm(why[1][1]), '&', nm(why[2][0]), '*K^%d' % why[2][2], nm(why[2][1]))
    elif why[0] == 'CH': print('  CH     ', s, '   from', why[1], why[2])
    elif why[0] == 'CP':
        bb, cc, j, f1, f2, f3, f4, md = why[1:]
        print('  CP     ', s, f'   pair ({nm(bb)},{nm(cc)}) j={j}: K^{f1[2]}{nm(f1[0])} and K^{f3[2]}{nm(f3[0])} both perp {nm(bb)}, K^{j}{nm(cc)}; indep via {md}')
