#!/usr/bin/env python3
"""Audit of a written CNF (track B2): the DIMACS file that drup_check verified must consist of
exactly (i) the clauses of graph_sat.build(P, B, None, True, False), (ii) [lex] the clauses of
symbreak.clauses, and (iii) the union of the full relabelling orbits of the exact cores, with
the orbits recomputed here independently (all 4! setting permutations x 6^4 outcome
permutations, applied to each core), not with cegar.images.

usage: cnf_audit.py STATE_JSON CNF_GZ [--no-lex]
"""
import gzip
import itertools
import json
import sys

import b2util as U


def main():
    st = json.load(open(sys.argv[1]))
    path = sys.argv[2]
    lex = '--no-lex' not in sys.argv
    import graph_sat as GS
    import symbreak
    P, B = st['P'], st['B']
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    evar = {}
    for u, v in cross:
        evar[ids.id(('e', u, v))] = frozenset((u, v))

    def ev(u, v):
        u, v = (u, v) if u < v else (v, u)
        return ids.id(('e', u, v))

    base = [tuple(c) for c in cnf.clauses]
    lexc = [tuple(c) for c in symbreak.clauses(P, ev, ids)] if lex else []
    # independent orbit computation
    orbit = set()
    for C in st['cores']:
        C = [(tuple(u), tuple(v)) for u, v in C]
        for sig in itertools.permutations(range(P)):
            for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
                img = frozenset(frozenset(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])))
                                for u, v in C)
                orbit.add(img)
    with gzip.open(path, 'rt') as f:
        lines = [l for l in f if not l.startswith('c')]
    hdr = lines[0].split()
    cls = [tuple(int(x) for x in l.split()[:-1]) for l in lines[1:]]
    assert lines[1].split()[-1] == '0'
    nb, nl = len(base), len(lexc)
    ok_base = cls[:nb] == base
    ok_lex = cls[nb:nb + nl] == lexc
    rest = cls[nb + nl:]
    imgs = set()
    bad = 0
    for c in rest:
        if not all(l < 0 and -l in evar for l in c):
            bad += 1
            continue
        imgs.add(frozenset(evar[-l] for l in c))
    out = {'header': hdr[2:], 'clauses_read': len(cls), 'base_match': ok_base, 'lex_match': ok_lex,
           'image_clauses': len(rest), 'distinct_image_sets': len(imgs), 'non_image_clauses': bad,
           'independent_orbit_size': len(orbit), 'images_equal_orbit_union': imgs == orbit,
           'duplicate_image_clauses': len(rest) - len(imgs)}
    print(json.dumps(out))
    return 0 if (ok_base and ok_lex and bad == 0 and imgs == orbit) else 1


if __name__ == '__main__':
    sys.exit(main())
