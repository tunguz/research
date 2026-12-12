#!/usr/bin/env python3
"""My audit of the track's DIMACS file proof/P4B11_B2.cnf.gz (the formula as literally claimed):
it must equal  graph_sat.build(4, 11, None, True, False) clauses  +  symbreak.clauses (lex)  +
the union of the relabelling orbits of the 25 cores (orbits from MY my_cnf.core_images).
graph_sat/symbreak are imported read-only as the model definition.  Also decompresses the CNF and
the track's DRAT proof into ./proof/ so that my own checker (myrup) can check them.
"""
import gzip
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '../../../../nonmax')))
import graph_sat as GS
import symbreak
import my_cnf as M


def main():
    state, cnf_gz, drat_gz, out = sys.argv[1:5]
    cores = [[tuple(map(tuple, e)) for e in C] for C in json.load(open(state))['cores']]
    cnf, ids, V, cross = GS.build(4, 11, None, True, False)

    def ev(u, v):
        u, v = (u, v) if u < v else (v, u)
        return ids.id(('e', u, v))

    base = [tuple(c) for c in cnf.clauses]
    lexc = [tuple(c) for c in symbreak.clauses(4, ev, ids)]
    evar = {ids.id(('e', u, v)): (u, v) for u, v in cross}
    allimgs = set()
    for C in cores:
        allimgs |= M.core_images(C, 4)
    with gzip.open(cnf_gz, 'rt') as f:
        text = f.read()
    with open(os.path.join(HERE, 'proof/track_P4B11_B2.cnf'), 'w') as g:
        g.write(text)
    lines = [l for l in text.splitlines() if l and not l.startswith('c')]
    hdr = lines[0].split()
    cls = []
    for l in lines[1:]:
        t = [int(x) for x in l.split()]
        assert t[-1] == 0
        cls.append(tuple(t[:-1]))
    nb, nl = len(base), len(lexc)
    res = {'header': hdr, 'n_clauses_file': len(cls), 'n_base': nb, 'n_lex': nl,
           'n_my_images': len(allimgs), 'max_var_model': ids.top}
    res['base_equal'] = cls[:nb] == base
    res['lex_equal'] = cls[nb:nb + nl] == lexc
    rest = cls[nb + nl:]
    file_imgs = set()
    bad = 0
    for c in rest:
        if all(l < 0 and -l in evar for l in c):
            file_imgs.add(frozenset(evar[-l] for l in c))
        else:
            bad += 1
    res['rest_clauses'] = len(rest)
    res['rest_non_edge_clauses'] = bad
    res['rest_distinct_images'] = len(file_imgs)
    res['images_equal_my_orbits'] = file_imgs == allimgs
    res['header_vars_ok'] = int(hdr[2]) >= ids.top
    res['header_clauses_ok'] = int(hdr[3]) == len(cls)
    with gzip.open(drat_gz, 'rt') as f, open(os.path.join(HERE, 'proof/track_P4B11_B2.drat'), 'w') as g:
        for line in f:
            g.write(line)
    print(res)
    json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
