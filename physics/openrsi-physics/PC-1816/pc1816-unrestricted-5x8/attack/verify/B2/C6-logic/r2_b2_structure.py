#!/usr/bin/env python3
"""C6 (round 2): B2's CNF blocking part = union of full orbits of the 25 cores in state_fresh.json,
and each B2 certificate file certifies exactly that core (combinatorial, distinct_rays False)."""
import gzip
import itertools
import json
import os

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
B2CNF = os.path.join(ROOT, 'attack/exact/cegar4x11/proof/P4B11_B2.cnf.gz')
B2STATE = os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')
CERTDIR = os.path.join(ROOT, 'attack/exact/cegar4x11/certificates')
HERE = os.path.dirname(os.path.abspath(__file__))
NPREFIX = 16362 + 1145


def norm(edges):
    out = set()
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        out.add((u, v) if u < v else (v, u))
    return frozenset(out)


def orbit(core, P=4):
    out = set()
    perms = list(itertools.permutations(range(3)))
    for sp in itertools.permutations(range(P)):
        for ops in itertools.product(perms, repeat=P):
            out.add(norm([((sp[x], ops[x][i]), (sp[y], ops[y][j])) for (x, i), (y, j) in core]))
    return out


def main():
    import sys
    sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
    import graph_sat as GS
    cnf, ids, V, cross = GS.build(4, 11, None, True, False)
    emap = {}
    for u, v in itertools.combinations(V, 2):
        if u[0] != v[0]:
            k = ('e', u, v) if u < v else ('e', v, u)
            emap[ids.obj2id[k]] = k[1:]
    rest = []
    cur = []
    n = 0
    with gzip.open(B2CNF, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    if n >= NPREFIX:
                        rest.append(frozenset(emap[-l] for l in cur))
                    n += 1
                    cur = []
                else:
                    cur.append(x)
    cores = json.load(open(B2STATE))['cores']
    union = set()
    rows = []
    for k, C in enumerate(cores):
        Ct = [tuple(map(tuple, e)) for e in C]
        union |= orbit(Ct)
        cert = json.load(open(os.path.join(CERTDIR, f'B2_core{k:03d}.json')))
        rows.append({'core': k, 'edges': len(C), 'cert_method': cert['method'],
                     'distinct_rays': cert['assumptions'].get('distinct_rays'),
                     'cert_edges_equal_core': norm(cert['edges']) == norm(C)})
    res = {'b2_rest': len(rest), 'b2_rest_distinct': len(set(rest)), 'union': len(union),
           'rest_eq_union': set(rest) == union,
           'all_combinatorial': all(r['cert_method'] == 'combinatorial' for r in rows),
           'any_distinct_rays': any(r['distinct_rays'] for r in rows),
           'all_cert_edges_equal_core': all(r['cert_edges_equal_core'] for r in rows),
           'settings_per_core': [len({u[0] for e in C for u in e}) for C in cores],
           'rows': rows}
    print(json.dumps({k: v for k, v in res.items() if k != 'rows'}))
    with open(os.path.join(HERE, 'r2_b2_structure.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
