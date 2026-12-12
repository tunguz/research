#!/usr/bin/env python3
"""Print human-readable derivations (from mp_closure.py) for sample certified cores."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from mp_closure import Closure, verify_trace
BASE = os.path.normpath(os.path.join(HERE, '../../../../nonmax/results'))

def name(v):
    return 'XYZWV'[v // 3] + str(v % 3)

def fmt(f):
    t, a, b, e = f
    return (f'{name(a)}^* K^{e} {name(b)} = 0' if t == 'O' else f'{name(a)} ~ K^{e} {name(b)}')

def derivation(cl, f, seen, lines):
    if f in seen:
        return
    seen.add(f)
    why = cl.just[f]
    for g in why[1:]:
        if isinstance(g, tuple) and len(g) == 4 and g[0] in ('O', 'P'):
            derivation(cl, g, seen, lines)
        elif isinstance(g, tuple) and g and g[0] == 'indep-orth':
            derivation(cl, g[1], seen, lines)
    if why[0] in ('axiom-edge', 'axiom-setting', 'axiom-self'):
        if why[0] != 'axiom-self':
            lines.append(f'  {fmt(f):28s} [{why[0]}]')
    elif why[0] in ('sym', 'inv'):
        lines.append(f'  {fmt(f):28s} [{why[0]} of {fmt(why[1])}]')
    else:
        extra = ''
        if why[0] == 'R3':
            extra = ' indep:' + (fmt(why[5][1]) if why[5][0] == 'indep-orth' else 'distinct rays')
        lines.append(f'  {fmt(f):28s} [{why[0]} from ' + '; '.join(fmt(g) for g in why[1:5] if isinstance(g, tuple) and len(g) == 4) + extra + ']')

out = []
for tag, P, k, distinct in (('P4B11', 4, 0, False), ('P4B11', 4, 19, True), ('B8', 5, 2, False), ('B8', 5, 4, True)):
    core = json.load(open(os.path.join(BASE, f'cegar_{tag}_state.json')))['cores'][k]
    cl = Closure(P, core, 4, distinct).run()
    c = cl.contradictions()[0]
    lines = []
    seen = set()
    for g in c[1:]:
        derivation(cl, g, seen, lines)
    ok = all(verify_trace(cl, g, P, core, 4, distinct) for g in c[1:])
    out.append(f'== {tag} core {k} ({"distinct-ray" if distinct else "coincident-allowed"} mode), edges '
               f'{[(name(3*x+i), name(3*y+j)) for (x,i),(y,j) in core]}')
    out.extend(lines)
    out.append(f'  CONTRADICTION: {c[0]} using ' + '; '.join(fmt(g) for g in c[1:]) + f'   (trace re-verified: {ok})')
open(os.path.join(HERE, 'sample_certificates.txt'), 'w').write('\n'.join(out) + '\n')
print('\n'.join(out))
