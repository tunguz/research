#!/usr/bin/env python3
"""C5-logic (round 2): audit each replicate's exact-only CNF (the file the DRAT proof is checked against).

For each replicate the CNF on disk must be exactly
  base  = nonmax/graph_sat.build(4, 11, None, tri_extra=True, symbreak=False) clauses (in order),
  lex   = nonmax/symbreak.clauses(4, ev, pool) (in order),
  rest  = negative clauses on EDGE variables whose edge sets are exactly the union of the full
          relabelling orbits of the run's certified cores (orbits computed here with an own
          implementation over all 4! * 6^4 relabellings, not cegar.images).
Soundness needs only: every clause outside base+lex is the blocking clause of a relabelled certified
core (extra clauses would be unsound; missing ones would be harmless) -- both directions are reported.
Also: header var/clause counts, no empty clause, no positive literal / non-edge variable in the rest.
Writes r2_cnf_audit.json.
"""
import gzip
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'exact', 'cegar4x11'))
sys.path.insert(0, B2)
import b2util as U  # noqa: E402,F401


def my_orbit(core, P):
    out = set()
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            img = []
            for u, v in core:
                a = (sig[u[0]], pis[u[0]][u[1]])
                b = (sig[v[0]], pis[v[0]][v[1]])
                img.append((a, b) if a < b else (b, a))
            out.add(frozenset(img))
    return out


def audit(name):
    import graph_sat as GS
    import symbreak
    d = os.path.join(B2, 'runs', name)
    st = json.load(open(os.path.join(d, 'state.json')))
    P, B = st['P'], st['B']
    cnf_path = os.path.join(d, 'proof', f'P4B11_{name}.cnf.gz')
    t0 = time.time()
    hdr = None
    clauses = []
    with gzip.open(cnf_path, 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = line.split()
                continue
            lits = [int(x) for x in line.split()]
            assert lits and lits[-1] == 0 and 0 not in lits[:-1], 'malformed clause line'
            clauses.append(lits[:-1])
    cnf, pool, V, cross = GS.build(P, B, None, True, False)
    base = [list(c) for c in cnf.clauses]
    edge_id = {}
    for u, v in cross:
        key = ('e', min(u, v), max(u, v))
        assert key in pool.obj2id, 'edge variable missing from the base pool'
        edge_id[(min(u, v), max(u, v))] = pool.obj2id[key]
    nv_base = pool.top

    def ev(u, v):
        u, v = tuple(u), tuple(v)
        if u > v:
            u, v = v, u
        return edge_id[(u, v)]

    lex = symbreak.clauses(P, ev, pool)
    nb, nl = len(base), len(lex)
    rec = {'run': name, 'header': hdr[2:] if hdr else None, 'clauses_read': len(clauses), 'base_clauses': nb,
           'lex_clauses': nl, 'base_vars_top': nv_base, 'pool_top_after_lex': pool.top}
    rec['header_ok'] = bool(hdr) and int(hdr[2]) == max(abs(l) for c in clauses for l in c) and int(hdr[3]) == len(clauses)
    rec['empty_clauses'] = sum(1 for c in clauses if not c)
    rec['base_match'] = clauses[:nb] == base
    rec['lex_match'] = clauses[nb:nb + nl] == lex
    inv = {vid: e for e, vid in edge_id.items()}
    rest = clauses[nb + nl:]
    bad = 0
    sets = []
    for c in rest:
        if any(l > 0 or -l not in inv for l in c):
            bad += 1
            continue
        sets.append(frozenset(inv[-l] for l in c))
    rec['rest_clauses'] = len(rest)
    rec['rest_not_negative_edge_clauses'] = bad
    rest_set = set(sets)
    rec['rest_duplicates'] = len(sets) - len(rest_set)
    orbit_union = set()
    for C in st['cores']:
        orbit_union |= my_orbit(U.edges_from_json(C), P)
    rec['orbit_union_size'] = len(orbit_union)
    rec['rest_minus_orbits'] = len(rest_set - orbit_union)     # would be UNSOUND clauses
    rec['orbits_minus_rest'] = len(orbit_union - rest_set)     # would be missing (harmless) clauses
    rec['exact_only'] = (rec['base_match'] and rec['lex_match'] and bad == 0 and rec['rest_minus_orbits'] == 0
                         and rec['empty_clauses'] == 0)
    rec['seconds'] = round(time.time() - t0, 1)
    return rec


def main():
    out = []
    for nm in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        r = audit(nm)
        out.append(r)
        print(json.dumps(r), flush=True)
    with open(os.path.join(HERE, 'r2_cnf_audit.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
