#!/usr/bin/env python3
"""Verifier C3-logic: re-run the depth-limited split of deep_split_probe.py for given library files and
export every leaf certificate (to deepsplit_certs/) with its branch conditions, so that the
'unconditional' verdict is exact and re-checkable by check_coinc.py and indep_check.py.
A leaf certificate for branch (C, Nfix) must use only coincidences in C and non-coincidences in Nfix.
usage: deep_export.py DEPTH FILE...
"""
import itertools
import json
import os
import sys

sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2/steered/coincident')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TRACK)
import cclosure as CC  # noqa: E402


def vk(p):
    a, b = tuple(p[0]), tuple(p[1])
    return (a, b) if a < b else (b, a)


def main():
    depth = int(sys.argv[1])
    lib = json.load(open(os.path.join(TRACK, 'lib/P5.json')))
    arch = {}
    for src in lib['sources']:
        tag, path = src.split('=', 1)
        arch[tag] = json.load(open(os.path.join(TRACK, path)))['cores']
    od = os.path.join(HERE, 'deepsplit_certs')
    os.makedirs(od, exist_ok=True)
    V = [(x, i) for x in range(5) for i in range(3)]
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    manifest = []
    for fn in sys.argv[2:]:
        c0 = json.load(open(os.path.join(TRACK, 'lib/P5_certs_v2', fn)))
        s = c0['source']
        E_all = sorted({vk(p) for p in arch[s['archive']][s['archive_index']]})
        leaves = []

        def prove(C, Nf, d):
            c, u = CC.certify_comb(5, E_all, sorted(C), sorted(Nf), 4)
            if c is not None:
                assert {tuple(map(tuple, p)) for p in u['C']} <= set(C)
                assert {tuple(map(tuple, p)) for p in u['N']} <= set(Nf)
                assert set(u['E']) <= set(E_all)
                c = json.loads(json.dumps(c))
                c['source'] = {'archive': s['archive'], 'archive_index': s['archive_index'], 'library_cert': fn,
                               'branch_C': [[list(a), list(b)] for a, b in sorted(C)],
                               'branch_N': [[list(a), list(b)] for a, b in sorted(Nf)]}
                name = f'{fn[:-5]}_leaf{len(leaves)}.json'
                json.dump(c, open(os.path.join(od, name), 'w'))
                leaves.append({'cert': 'deepsplit_certs/' + name, 'C': c['source']['branch_C'], 'N': c['source']['branch_N']})
                return True
            if d == 0:
                return False
            others = [p for p in cross if p not in C and p not in Nf]
            c, u = CC.certify_comb(5, E_all, sorted(C), sorted(Nf | set(others)), 4)
            if c is None:
                return False
            new = [tuple(map(tuple, p)) for p in u['N'] if tuple(map(tuple, p)) not in Nf]
            if not new:
                return False
            n = new[0]
            return prove(C | {n}, Nf, d - 1) and prove(C, Nf | {n}, d - 1)

        ok = prove(frozenset(), frozenset(), depth)
        manifest.append({'library_cert': fn, 'unconditional': ok, 'leaves': leaves})
    json.dump(manifest, open(os.path.join(HERE, 'deepsplit_manifest.json'), 'w'), indent=1)
    print(json.dumps(manifest, indent=1))


if __name__ == '__main__':
    main()
