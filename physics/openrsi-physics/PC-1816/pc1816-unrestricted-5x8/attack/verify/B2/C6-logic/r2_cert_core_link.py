#!/usr/bin/env python3
"""C6 (round 2): direct link check between B1's certificate files and the sets blocked in B1's CNF.
For each of the 27 blocked sets (25 archived P4 cores with a certificate + 2 X4 sets), the certified
edge set ('edges' field of the certificate) must lie in the S_3 wr S_4 orbit of the saved core (then
the blocked orbit equals the orbit of a certified-unrealizable edge set).  Also reports the
certificate's assumptions (distinct_rays must be False) and method.  Own orbit code."""
import itertools
import json
import os

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
ARCH = os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')
X4 = os.path.join(ROOT, 'attack/exact/certify/exact_cegar_X4_state.json')
CERTDIR = os.path.join(ROOT, 'attack/exact/certify/certificates')
HERE = os.path.dirname(os.path.abspath(__file__))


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
    arch = json.load(open(ARCH))['cores']
    x4 = json.load(open(X4))['cores']
    rows = []
    for tag, k, C in [('P4', k, arch[k]) for k in range(len(arch))] + [('X4', k, x4[k]) for k in range(len(x4))]:
        fn = os.path.join(CERTDIR, f'{tag}_core{k:03d}.json')
        if not os.path.exists(fn):
            rows.append({'set': f'{tag}_{k}', 'cert': None})
            continue
        cert = json.load(open(fn))
        ce = norm(cert['edges'])
        core = norm(C)
        rows.append({'set': f'{tag}_{k}', 'method': cert['method'],
                     'distinct_rays': cert['assumptions'].get('distinct_rays'),
                     'cert_edges_equal_saved': ce == core,
                     'cert_edges_in_orbit_of_saved': ce in orbit([tuple(map(tuple, e)) for e in C]),
                     'has_relabeling': 'relabeling' in cert,
                     'source': cert.get('source')})
    ok = [r for r in rows if r.get('cert') is not None or 'method' in r]
    res = {'rows': rows,
           'with_cert': sum(1 for r in rows if 'method' in r),
           'all_linked': all(r['cert_edges_in_orbit_of_saved'] for r in rows if 'method' in r),
           'any_distinct_rays': any(r['distinct_rays'] for r in rows if 'method' in r),
           'no_cert': [r['set'] for r in rows if 'method' not in r]}
    print(json.dumps({k: v for k, v in res.items() if k != 'rows'}))
    with open(os.path.join(HERE, 'r2_cert_core_link.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
