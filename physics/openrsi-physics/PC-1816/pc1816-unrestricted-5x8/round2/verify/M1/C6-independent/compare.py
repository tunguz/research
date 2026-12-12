#!/usr/bin/env python3
"""Compare a proved track CNF with the independently generated formula, clause by clause, over semantic names.

usage: compare.py TRACK_PREFIX P B|all OUTJSON
Reads TRACK_PREFIX.cnf.gz and TRACK_PREFIX.varmap.json.gz (inputs only).  Every track clause whose variables
are all named non-lex variables must be one of the independently generated clauses (as a set of signed
semantic names) and vice versa.  The remaining track clauses must use only (a) lex variables and edge
variables (lex-leader block) or (b) unnamed variables and Bob-group variables (cardinality counter).
Also reports whether any distinct-ray clause (-P(a,b,0) on a cross pair) or any clause outside the
generated schemas (e.g. a blocked core) is present.
"""
import gzip
import json
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen


def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x


def main():
    pre, P, Bs, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    B = None if Bs == 'all' else int(Bs)
    vm = json.load(gzip.open(pre + '.varmap.json.gz', 'rt'))
    name = {int(k): tup(v) for k, v in vm.items()}
    pool, sec = gen.build(P, B)
    mine = {}
    for s, cls in sec.items():
        if s == 'card':
            continue
        for c in cls:
            key = frozenset((l > 0, pool.names[abs(l) - 1]) for l in c)
            mine.setdefault(key, s)
    theirs_sem = Counter()
    lexc, cardc, other = [], [], []
    nv = ncl = None
    with gzip.open(pre + '.cnf.gz', 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                _, _, nv, ncl = line.split()
                continue
            lits = [int(t) for t in line.split()[:-1]]
            names = [name.get(abs(l)) for l in lits]
            if any(n is None for n in names):
                cardc.append((lits, names))
                continue
            if any(isinstance(n[0], tuple) and n[0][0] == 'lex' for n in names):
                lexc.append((lits, names))
                continue
            theirs_sem[frozenset((l > 0, n) for l, n in zip(lits, names))] += 1
    ts = set(theirs_sem)
    ms = set(mine)
    only_theirs = ts - ms
    only_mine = ms - ts
    # aux-block sanity
    lex_bad = [l for l, n in lexc if not all((isinstance(x[0], tuple) and x[0][0] == 'lex') or x[0] == 'e'
                                             for x in n if x is not None)]
    card_bad = [l for l, n in cardc if not all(x is None or x[0] in ('g1', 'g2', 'g3') for x in n)]
    card_vars_named = Counter(x[0] for l, n in cardc for x in n if x is not None)
    dr = [c for c in ts if len(c) == 1 and list(c)[0][1][0] == 'P' and not list(c)[0][0]
          and list(c)[0][1][3] == 0 and list(c)[0][1][1][0] != list(c)[0][1][2][0]]
    res = {'track_prefix': pre, 'P': P, 'B': Bs, 'track_header': {'vars': int(nv), 'clauses': int(ncl)},
           'track_semantic_clauses': sum(theirs_sem.values()), 'track_semantic_distinct': len(ts),
           'track_duplicate_semantic_clauses': sum(v - 1 for v in theirs_sem.values() if v > 1),
           'independent_semantic_clauses': len(ms),
           'only_in_track': len(only_theirs), 'only_in_independent': len(only_mine),
           'only_in_track_examples': [sorted(map(str, c)) for c in list(only_theirs)[:10]],
           'only_in_independent_examples': [sorted(map(str, c)) for c in list(only_mine)[:10]],
           'independent_sections_matched': dict(Counter(mine[c] for c in ms & ts)),
           'lex_clauses': len(lexc), 'lex_clauses_with_non_edge_semantic_vars': len(lex_bad),
           'card_clauses': len(cardc), 'card_clauses_with_non_group_named_vars': len(card_bad),
           'card_named_var_kinds': dict(card_vars_named),
           'distinct_ray_unit_clauses_present': len(dr),
           'identical_modulo_lex_and_card': (not only_theirs and not only_mine and not lex_bad and not card_bad)}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
