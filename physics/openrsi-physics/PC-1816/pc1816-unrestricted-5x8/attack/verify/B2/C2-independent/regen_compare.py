#!/usr/bin/env python3
"""C2 independent check: regenerate the exact-only 4x11 CNF from its definition and compare it with the
archived proof/P4B11_B2.cnf.gz clause by clause.

Definition (from state_fresh.json 'model' and the B2 summary):
  base  = nonmax/graph_sat.py build(P=4, B=11, E=None, tri_extra=True, symbreak=False)
  lex   = nonmax/symbreak.py clauses(P, ev, pool)   (same IDPool, after build)
  cores = for every core C in state_fresh.json and every relabelling g in S_4 x S_3^4 (settings permuted,
          outcomes permuted independently inside each setting), the clause  OR_{(u,v) in g(C)} -e(u,v).

The orbit code below is written independently (it does not call cegar.images or any track script); only
graph_sat/symbreak (the archived model definition) are imported to obtain the base/lex clauses and the
variable numbering.  usage: regen_compare.py STATE_JSON CNF_GZ OUT_JSON
"""
import collections
import gzip
import itertools
import json
import sys
import time

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, ROOT + '/nonmax')
import graph_sat as GS  # noqa: E402
import symbreak  # noqa: E402


def read_cnf(path):
    header = None
    clauses = []
    cur = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith('c'):
                continue
            if s.startswith('p'):
                header = s.split()
                continue
            for tok in s.split():
                v = int(tok)
                if v == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(v)
    assert not cur, 'unterminated clause'
    return header, clauses


def main():
    state_path, cnf_path, out_path = sys.argv[1:4]
    t0 = time.time()
    st = json.load(open(state_path))
    P, B = st['P'], st['B']
    assert (P, B) == (4, 11)
    cores = [[((e[0][0], e[0][1]), (e[1][0], e[1][1])) for e in C] for C in st['cores']]

    cnf, pool, V, cross = GS.build(P, B, None, True, False)
    base = [tuple(c) for c in cnf.clauses]

    def ev(u, v):
        u, v = (tuple(u), tuple(v))
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))

    # sanity: every cross pair already has a variable (no new ids created by ev for edges)
    top_before = pool.top
    edge_var = {}
    for u, v in itertools.combinations(V, 2):
        if u[0] != v[0]:
            edge_var[(u, v)] = ev(u, v)
    assert pool.top == top_before, 'edge variables must pre-exist'
    lex = [tuple(c) for c in symbreak.clauses(P, ev, pool)]

    # independent orbit computation: full group S_P x S_3^P acting on vertices (x, i) -> (s[x], pi[x][i])
    perms3 = list(itertools.permutations(range(3)))
    group = []
    for s in itertools.permutations(range(P)):
        for pis in itertools.product(perms3, repeat=P):
            group.append((s, pis))
    assert len(group) == 24 * 6 ** 4 == 31104

    def act(g, w):
        s, pis = g
        return (s[w[0]], pis[w[0]][w[1]])

    image_sets = set()
    per_core = []
    for C in cores:
        for (u, v) in C:
            assert u[0] != v[0] and 0 <= u[0] < P and 0 <= v[0] < P and 0 <= u[1] < 3 and 0 <= v[1] < 3
        orb = set()
        for g in group:
            img = []
            for (u, v) in C:
                a, b = act(g, u), act(g, v)
                img.append((a, b) if a < b else (b, a))
            orb.add(frozenset(img))
        # orbit-stabiliser consistency: |orbit| divides |group|
        assert len(group) % len(orb) == 0
        per_core.append(len(orb))
        image_sets |= orb
    image_clauses = [tuple(-edge_var[e] for e in sorted(img)) for img in image_sets]

    header, got = read_cnf(cnf_path)
    norm = lambda c: tuple(sorted(c))  # noqa: E731
    got_n = collections.Counter(norm(c) for c in got)
    exp_list = base + lex + image_clauses
    exp_n = collections.Counter(norm(c) for c in exp_list)

    res = {
        'header': header,
        'clauses_in_file': len(got),
        'max_var_in_file': max(abs(l) for c in got for l in c),
        'expected_counts': {'base': len(base), 'lex': len(lex), 'image_sets': len(image_sets),
                            'total': len(exp_list)},
        'per_core_orbit_sizes': per_core,
        'sum_per_core_orbit_sizes': sum(per_core),
        'pool_top_after_lex': pool.top,
        'multiset_equal': got_n == exp_n,
        'set_equal': set(got_n) == set(exp_n),
        'in_file_not_expected': sum((got_n - exp_n).values()),
        'expected_not_in_file': sum((exp_n - got_n).values()),
        'duplicates_in_file': sum(v - 1 for v in got_n.values() if v > 1),
        'file_prefix_equals_base_in_order': [tuple(c) for c in got[:len(base)]] == base,
        'file_next_equals_lex_in_order': [tuple(c) for c in got[len(base):len(base) + len(lex)]] == lex,
        'served00_unit_absent': [pool.id(('s', (0, 0)))] not in [list(c) for c in got if len(c) == 1],
        'unit_clauses_in_file': [list(c) for c in got if len(c) == 1],
        'image_clause_size_hist': dict(collections.Counter(len(c) for c in image_clauses)),
        'seconds': round(time.time() - t0, 1),
    }
    # the image part of the file, as sets of edges, equals the union of orbits
    tail = got[len(base) + len(lex):]
    inv = {v: k for k, v in edge_var.items()}
    tail_sets = set()
    bad_tail = 0
    for c in tail:
        if all(l < 0 and -l in inv for l in c):
            tail_sets.add(frozenset(inv[-l] for l in c))
        else:
            bad_tail += 1
    res['tail_clauses'] = len(tail)
    res['tail_non_negative_edge_clauses'] = bad_tail
    res['tail_sets_equal_orbit_union'] = tail_sets == image_sets
    print(json.dumps(res, indent=1))
    json.dump(res, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
