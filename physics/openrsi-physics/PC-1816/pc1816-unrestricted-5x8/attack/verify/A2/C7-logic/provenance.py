#!/usr/bin/env python3
"""Re-implementation of followup/check_metric_power_cores.find_obstruction WITH provenance
(same rules, same order), to print and inspect the derivation of a certificate.
Facts: ('O', a, b, m): a* K^m b = 0 ;  ('P', a, b, k): a ~ K^k b."""
import json, sys
from collections import defaultdict
from itertools import combinations, product
sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


def trace(settings, edges, power_limit=4, distinct_rays=False):
    V = list(product(range(settings), range(3)))
    O, Pp = defaultdict(set), defaultdict(set)
    why = {}

    def addO(a, b, m, r):
        if abs(m) <= power_limit:
            for x, y in ((a, b), (b, a)):
                if m not in O[x, y]:
                    O[x, y].add(m); why.setdefault(('O', x, y, m), r)

    def addP(a, b, k, r):
        if abs(k) <= power_limit:
            if k not in Pp[a, b]:
                Pp[a, b].add(k); why.setdefault(('P', a, b, k), r)
            if -k not in Pp[b, a]:
                Pp[b, a].add(-k); why.setdefault(('P', b, a, -k), ('sym', ('P', a, b, k)))

    def cnt():
        return sum(map(len, O.values())) + sum(map(len, Pp.values()))
    for a in V:
        addP(a, a, 0, ('refl',))
    for a, b in combinations(V, 2):
        if a[0] == b[0]:
            addO(a, b, 1, ('same setting',))
    for u, v in edges:
        addO(tuple(u), tuple(v), 0, ('edge',))
    while True:
        prev = cnt()
        for a, b in product(V, repeat=2):
            if O[a, b] and Pp[a, b]:
                m, k = min(O[a, b]), min(Pp[a, b])
                return ('positivity', a, b, m, k), why
            if distinct_rays and a != b and 0 in Pp[a, b]:
                return ('distinct', a, b), why
        for a, b in product(V, repeat=2):
            for k in sorted(Pp[a, b]):
                if a == b and k == 0:
                    continue
                for c in V:
                    for q in sorted(O[b, c]):
                        addO(a, c, q - k, ('trans-O', ('P', a, b, k), ('O', b, c, q)))
                    for s in sorted(Pp[b, c]):
                        addP(a, c, k + s, ('trans-P', ('P', a, b, k), ('P', b, c, s)))
        for b, c in combinations(V, 2):
            byd = defaultdict(list)
            for a in V:
                for m, n in product(sorted(O[a, b]), sorted(O[a, c])):
                    if (distinct_rays and m == n) or O[b, c]:
                        byd[n - m].append((a, m, n))
            for hits in byd.values():
                for (a, m, n), (d, p, q) in combinations(hits, 2):
                    addP(a, d, p - m, ('perp', b, c, ('O', a, b, m), ('O', a, c, n), ('O', d, b, p), ('O', d, c, q),
                                       ('indep-by', 'distinct' if (distinct_rays and m == n and not O[b, c]) else ('O', b, c, min(O[b, c])))))
        if cnt() == prev:
            return None, why


def show(f, why, depth=0, seen=None):
    seen = set() if seen is None else seen
    r = why.get(f)
    print('  ' * depth + f'{f}  <=  {r[0] if r else "?"}' + (f' {r[1:3]}' if r and r[0] == 'perp' else ''))
    if r is None or f in seen or r[0] in ('edge', 'same setting', 'refl'):
        return
    seen.add(f)
    for x in r[1:]:
        if isinstance(x, tuple) and x and x[0] in ('O', 'P'):
            show(x, why, depth + 1, seen)
        elif isinstance(x, tuple) and x and x[0] == 'indep-by' and isinstance(x[1], tuple):
            show(x[1], why, depth + 1, seen)


if __name__ == '__main__':
    shape, k = sys.argv[1], int(sys.argv[2])
    path, P = {'4x11': ('nonmax/results/cegar_P4B11_state.json', 4), '5x8': ('nonmax/results/cegar_B8_state.json', 5)}[shape]
    core = json.load(open(f'{ROOT}/{path}'))['cores'][k]
    print('edges:', core)
    res, why = trace(P, core, 4, False)
    print('contradiction (coincident allowed):', res)
    if res and res[0] == 'positivity':
        _, a, b, m, kk = res
        show(('O', a, b, m), why)
        show(('P', a, b, kk), why)
