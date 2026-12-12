#!/usr/bin/env python3
"""Numerical sanity check (not a proof): the certified X4 sets, and the 7-edge three-setting subset
that the X4_core001 certificate actually uses, should NOT be numerically realizable; a one-edge-
deleted subgraph of the 7-edge set is tested as a positive control.  Uses nonmax/real3.py
(G = diag(1, e^s1, e^s2), |s| <= 5, residual^2 < 1e-20 counts as realizable)."""
import json
import sys
from multiprocessing import get_context

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax')
CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], len(parts)


def main():
    import real3 as R3
    x4 = json.load(open(CERT + '/exact_cegar_X4_state.json'))['cores']
    c1 = json.load(open(CERT + '/certificates/X4_core001.json'))
    used7 = sorted({tuple(sorted((tuple(f['a']), tuple(f['b'])))) for f in c1['facts'] if f['rule'] == 'edge'})
    tests = [('X4_core000 (11 edges)', [tuple(map(tuple, e)) for e in x4[0]]),
             ('X4_core001 (17 edges)', [tuple(map(tuple, e)) for e in x4[1]]),
             ('X4_core001 used 7-edge subset', used7)]
    for k in range(len(used7)):
        tests.append((f'positive control: used7 minus edge {k}', used7[:k] + used7[k + 1:]))
    ctx = get_context('spawn')
    with ctx.Pool(2) as pool:
        for name, E in tests:
            ce, Pc = compress(E)
            ok, c, z = R3.test(ce, Pc, pool, 24)
            print(json.dumps({'set': name, 'settings': Pc, 'edges': len(E), 'numerically_realizable': bool(ok),
                              'best_residual2': float(c)}), flush=True)


if __name__ == '__main__':
    main()
