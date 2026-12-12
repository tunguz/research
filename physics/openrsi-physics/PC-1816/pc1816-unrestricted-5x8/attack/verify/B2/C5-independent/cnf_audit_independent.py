#!/usr/bin/env python3
"""Independent audit of the four replicate exact-only CNFs (verifier C5-independent).

For each replicate run R:
  * reads runs/R/proof/P4B11_R.cnf.gz (the CNF whose DRAT proof was checked);
  * rebuilds the model clauses with the ARCHIVED model code only
    (nonmax/graph_sat.build(4, 11, None, True, False) and nonmax/symbreak.clauses), no track script;
  * recomputes, with my own code, the orbit of every exact core in runs/R/state.json under the full
    symmetry group S_4 (settings) x S_3^4 (outcomes within each setting), 31104 group elements;
  * checks: CNF = base clauses (same order) + lex clauses (same order) + exactly the multiset of
    orbit clauses (one clause per distinct image per core), and the header counts.
  * also checks that every core in state.json equals the 'edges' field of its certificate file.
writes cnf_audit_results.json
"""
import gzip
import itertools
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))          # pc1816-unrestricted-5x8
TR = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat as GS      # noqa: E402  (archived model definition)
import symbreak             # noqa: E402  (archived lex-leader clauses)

P, B = 4, 11


def read_cnf(path):
    hdr = None
    cls = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = tuple(int(x) for x in line.split()[2:4])
                continue
            lits = [int(x) for x in line.split()]
            if not lits:
                continue
            assert lits[-1] == 0 and 0 not in lits[:-1]
            cls.append(lits[:-1])
    return hdr, cls


GROUP = []
for sig in itertools.permutations(range(P)):
    for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
        GROUP.append((sig, pis))


def orbit(core):
    imgs = set()
    for sig, pis in GROUP:
        img = []
        for (x, i), (y, j) in core:
            a, b = (sig[x], pis[x][i]), (sig[y], pis[y][j])
            img.append((a, b) if a < b else (b, a))
        imgs.add(frozenset(img))
    return imgs


def main():
    cnf0, ids, V, cross = GS.build(P, B, None, True, False)
    base = [list(c) for c in cnf0.clauses]

    def ev(u, v):
        u, v = tuple(u), tuple(v)
        if v < u:
            u, v = v, u
        return ids.id(('e', u, v))

    lex = [list(c) for c in symbreak.clauses(P, ev, ids)]

    def evar(u, v):
        key = ('e', u, v) if u < v else ('e', v, u)
        assert key in ids.obj2id, f'no edge variable for {key}'
        return ids.obj2id[key]

    out = {}
    for name in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        d = os.path.join(TR, 'runs', name)
        st = json.load(open(os.path.join(d, 'state.json')))
        hdr, cls = read_cnf(os.path.join(d, 'proof', f'P4B11_{name}.cnf.gz'))
        r = {'header': hdr, 'clauses_read': len(cls), 'cores': len(st['cores'])}
        r['header_ok'] = (hdr[1] == len(cls) and hdr[0] == max(abs(l) for c in cls for l in c))
        nb, nl = len(base), len(lex)
        r['base_prefix_equal'] = cls[:nb] == base
        r['lex_block_equal'] = cls[nb:nb + nl] == lex
        rest = Counter(frozenset(c) for c in cls[nb + nl:])
        mine = Counter()
        cert_match = 0
        for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
            core = [(tuple(u), tuple(v)) for u, v in C]
            cert = json.load(open(os.path.join(d, 'certificates', info['cert_file'])))
            if {frozenset((tuple(u), tuple(v))) for u, v in cert['edges']} == {frozenset(e) for e in core} \
                    and cert['source']['core_index'] == k:
                cert_match += 1
            for img in orbit(core):
                mine[frozenset(-evar(u, v) for u, v in img)] += 1
        r['cert_edges_match_cores'] = cert_match
        r['image_clauses_in_cnf'] = sum(rest.values())
        r['image_clauses_recomputed'] = sum(mine.values())
        r['image_multiset_equal'] = rest == mine
        r['only_negative_edge_literals_in_images'] = all(
            all(l < 0 for l in c) for c in rest)
        r['ok'] = all([r['header_ok'], r['base_prefix_equal'], r['lex_block_equal'], r['image_multiset_equal'],
                       cert_match == len(st['cores'])])
        out[name] = r
        print(name, json.dumps(r), flush=True)
    out['base_clauses'] = len(base)
    out['lex_clauses'] = len(lex)
    with open(os.path.join(HERE, 'cnf_audit_results.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
