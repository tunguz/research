#!/usr/bin/env python3
"""C6 (round 2) structure audit of B1's archived CNF certify/sat_proof/P4B11_exact.cnf.gz.

Checks (read-only on the archived files):
 1. The CNF parses; header counts match.
 2. Clause-by-clause comparison against an independent regeneration of what sat_proof.py claims to
    write: graph_sat.build(4, 11, None, True, False) clauses, then symbreak.clauses, then the
    blocking clauses of the relabelling orbits of the selected cores.  The orbit is computed here
    with my own code (all 4!*6^4 = 31104 elements of S_3 wr S_4 applied to the edge set), NOT with
    cegar.images, and compared with cegar.images as a cross-check.
 3. The base+lex prefix of B1's CNF equals the base+lex prefix of B2's CNF (proof/P4B11_B2.cnf.gz).
 4. Every non-prefix clause of B1's CNF is all-negative over edge variables, and the edge sets are
    exactly the union of the orbits of: archived cores with a B1 certificate file (25) + the 2 X4 sets.
 5. Which archived cores are NOT in the union (expect 16, 21, 22: uncertified).
"""
import gzip
import itertools
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))

B1CNF = os.path.join(ROOT, 'attack/exact/certify/sat_proof/P4B11_exact.cnf.gz')
B2CNF = os.path.join(ROOT, 'attack/exact/cegar4x11/proof/P4B11_B2.cnf.gz')
ARCH = os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')
X4 = os.path.join(ROOT, 'attack/exact/certify/exact_cegar_X4_state.json')
CERTDIR = os.path.join(ROOT, 'attack/exact/certify/certificates')
B1SUM = os.path.join(ROOT, 'attack/exact/certify/summary.json')


def read_cnf(path):
    hdr = None
    cls = []
    cur = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = line.split()
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    cls.append(tuple(cur))
                    cur = []
                else:
                    cur.append(v)
    assert not cur, 'unterminated clause'
    return hdr, cls


def my_orbit(core, P=4):
    """All images of an edge set under S_3 wr S_P (independent implementation)."""
    out = set()
    outcome_perms = list(itertools.permutations(range(3)))
    for sp in itertools.permutations(range(P)):
        for ops in itertools.product(outcome_perms, repeat=P):
            img = set()
            for (x, i), (y, j) in core:
                a = (sp[x], ops[x][i])
                b = (sp[y], ops[y][j])
                img.add((a, b) if a < b else (b, a))
            out.add(frozenset(img))
    return out


def main():
    import graph_sat as GS
    import symbreak
    from cegar import images, canon
    res = {}
    h1, c1 = read_cnf(B1CNF)
    h2, c2 = read_cnf(B2CNF)
    res['b1_header'] = h1
    res['b1_n'] = len(c1)
    res['b2_header'] = h2
    res['b2_n'] = len(c2)
    res['b1_header_ok'] = int(h1[3]) == len(c1)
    res['b2_header_ok'] = int(h2[3]) == len(c2)

    cnf, ids, V, cross = GS.build(4, 11, None, True, False)
    base = [tuple(c) for c in cnf.clauses]

    def ev(u, v):
        u, v = canon((u, v))
        return ids.id(('e', u, v))

    lex = [tuple(c) for c in symbreak.clauses(4, ev, ids)]
    nb, nl = len(base), len(lex)
    res['n_base'] = nb
    res['n_lex'] = nl
    res['b1_prefix_eq_regen'] = c1[:nb + nl] == base + lex
    res['b2_prefix_eq_regen'] = c2[:nb + nl] == base + lex
    res['b1_prefix_eq_b2_prefix'] = c1[:nb + nl] == c2[:nb + nl]

    # edge-variable map (all cross-setting pairs exist in the pool before blocking clauses)
    Vs = [(x, i) for x in range(4) for i in range(3)]
    emap = {}
    for u, v in itertools.combinations(Vs, 2):
        if u[0] != v[0]:
            emap[ev(u, v)] = (u, v)
    res['n_edge_vars'] = len(emap)
    maxvar_prefix = max(abs(l) for c in base + lex for l in c)
    res['max_var_prefix'] = maxvar_prefix
    rest = c1[nb + nl:]
    bad = [c for c in rest if any(l > 0 or (-l) not in emap for l in c)]
    res['b1_rest_n'] = len(rest)
    res['b1_rest_non_edge_or_positive'] = len(bad)
    rest_sets = [frozenset(emap[-l] for l in c) for c in rest]
    res['b1_rest_distinct'] = len(set(rest_sets))
    res['b1_rest_dupes'] = len(rest_sets) - len(set(rest_sets))
    res['b1_rest_len_mismatch'] = sum(1 for c, s in zip(rest, rest_sets) if len(c) != len(s))

    arch = json.load(open(ARCH))['cores']
    x4 = json.load(open(X4))['cores']
    have_cert = [k for k in range(len(arch)) if os.path.exists(os.path.join(CERTDIR, f'P4_core{k:03d}.json'))]
    summ = json.load(open(B1SUM))['P4']['rows']
    certified_rows = [r['core'] for r in summ if r['certified']]
    res['archived_total'] = len(arch)
    res['archived_with_cert_file'] = have_cert
    res['summary_certified_rows'] = certified_rows
    res['cert_files_eq_summary'] = have_cert == certified_rows
    methods = {r['core']: r['method'] for r in summ}
    res['method_counts_selected'] = {m: sum(1 for k in have_cert if methods[k] == m) for m in ('combinatorial', 'algebraic')}
    x4c = [json.load(open(os.path.join(CERTDIR, f'X4_core{k:03d}.json')))['method'] for k in range(len(x4))]
    res['x4_methods'] = x4c

    orbits = {}
    mism = {}
    for tag, C in [(f'P4_{k}', arch[k]) for k in range(len(arch))] + [(f'X4_{k}', x4[k]) for k in range(len(x4))]:
        Ct = [tuple(map(tuple, e)) for e in C]
        mine = my_orbit(Ct)
        theirs = images(Ct, 4)
        orbits[tag] = mine
        mism[tag] = (len(mine), len(theirs), mine == theirs)
    res['orbit_check'] = {k: list(v) for k, v in mism.items()}
    res['orbit_my_eq_cegar_all'] = all(v[2] for v in mism.values())

    sel_tags = [f'P4_{k}' for k in have_cert] + [f'X4_{k}' for k in range(len(x4))]
    union = set()
    for t in sel_tags:
        union |= orbits[t]
    rs = set(rest_sets)
    res['union_selected_size'] = len(union)
    res['rest_eq_union_selected'] = rs == union
    res['rest_minus_union'] = len(rs - union)
    res['union_minus_rest'] = len(union - rs)
    # are uncertified archived cores (or any of their images) blocked?
    unc = [k for k in range(len(arch)) if k not in have_cert]
    res['uncertified_archived'] = unc
    res['uncertified_images_blocked'] = {k: len(orbits[f'P4_{k}'] & rs) for k in unc}
    # are uncertified cores implied (some blocked set is a subset of an uncertified core image)? informative only
    # sequence order check vs sat_proof.py generation (cegar.images set order)
    regen_rest = []
    for t in sel_tags:
        if t.startswith('P4_'):
            C = arch[int(t[3:])]
        else:
            C = x4[int(t[3:])]
        C = [tuple(map(tuple, e)) for e in C]
        for img in images(C, 4):
            regen_rest.append(tuple(-ev(u, v) for u, v in img))
    res['b1_full_eq_regen_sequence'] = c1 == base + lex + regen_rest
    res['b1_full_eq_regen_as_sorted_clause_multiset'] = sorted(tuple(sorted(c)) for c in c1) == sorted(tuple(sorted(c)) for c in base + lex + regen_rest)
    print(json.dumps(res, indent=1, default=str))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'r2_cnf_structure.json'), 'w') as f:
        json.dump(res, f, indent=1, default=str)


if __name__ == '__main__':
    main()
