#!/usr/bin/env python3
"""C4 independent check, step 1: rebuild the 20-core formula and audit its composition.

Independent of track B2's scripts: only the archived model definition (nonmax/graph_sat.py,
nonmax/symbreak.py) is imported to define the base formula; the core orbits under the full
relabelling group S3 wr S4 (24 * 6^4 = 31104 elements) are computed here from scratch, with
no use of cegar.images / b2util.  The result is compared clause-by-clause (as multisets of
sorted literal tuples) with the track's proof/P4B11_B2_minimal.cnf.gz.

Writes: regen_minimal.cnf (plain DIMACS, my own regeneration), build_report.json,
        orbits.json (per-core orbit sizes / canonical forms), base_and_images.pkl (for step 2).
"""
import gzip
import itertools
import json
import os
import pickle
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
NONMAX = os.path.join(ROOT, 'nonmax')
TRACK = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
sys.path.insert(0, NONMAX)

SUB = [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24]


def main():
    t0 = time.time()
    import graph_sat as GS
    import symbreak
    st = json.load(open(os.path.join(TRACK, 'state_fresh.json')))
    P, B = st['P'], st['B']
    assert (P, B) == (4, 11), (P, B)
    cores = [[(tuple(u), tuple(v)) for u, v in C] for C in st['cores']]
    rep = {'P': P, 'B': B, 'n_cores_in_state': len(cores)}

    # ---- base formula (model definition): graph_sat with served-vertex clause off + lex-leader
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    base_gs = [list(c) for c in cnf.clauses]
    top_after_gs = ids.top

    def ev(u, v):
        u, v = tuple(u), tuple(v)
        if v < u:
            u, v = v, u
        assert u[0] != v[0], ('same-setting edge', u, v)
        return ids.obj2id[('e', u, v)]          # KeyError rather than silently creating a var

    base_lex = symbreak.clauses(P, ev, ids)
    base = base_gs + base_lex
    rep['base_graph_sat_clauses'] = len(base_gs)
    rep['base_lex_clauses'] = len(base_lex)
    rep['base_clauses'] = len(base)
    rep['vars_after_graph_sat'] = top_after_gs
    rep['vars_after_lex'] = ids.top
    # group variables (Bob groups) count, for the record
    ng = sum(1 for k in ids.obj2id if isinstance(k, tuple) and k and k[0] in ('g1', 'g2', 'g3'))
    rep['bob_group_vars'] = ng

    # ---- orbits under the full relabelling group, computed from scratch
    group = [(sp, perms) for sp in itertools.permutations(range(P))
             for perms in itertools.product(itertools.permutations(range(3)), repeat=P)]
    assert len(group) == 24 * 6 ** 4

    def act(g, edges):
        sp, perms = g
        out = []
        for (x, i), (y, j) in edges:
            a = (sp[x], perms[x][i])
            b = (sp[y], perms[y][j])
            out.append((a, b) if a < b else (b, a))
        return frozenset(out)

    orbits = []
    for k, C in enumerate(cores):
        for (u, v) in C:
            assert u[0] != v[0]
        Cs = frozenset(((u, v) if u < v else (v, u)) for u, v in C)
        assert len(Cs) == len(C), ('duplicate edge in core', k)
        orb = {act(g, C) for g in group}
        orbits.append(orb)
    canon = [min(tuple(sorted(img)) for img in orb) for orb in orbits]
    rep['orbit_sizes_all'] = [len(o) for o in orbits]
    rep['all_25_orbits_distinct'] = len(set(canon)) == len(canon)
    # pairwise disjointness of orbits (implied by distinct canonical forms, checked directly)
    allimgs = Counter(img for o in orbits for img in o)
    rep['orbits_pairwise_disjoint'] = all(c == 1 for c in allimgs.values())
    # closure of each orbit under the 11 symbreak generators (and the whole group, implicitly)
    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)
    closed = True
    for o in orbits:
        for m in gens:
            for img in o:
                im2 = frozenset(tuple(sorted((m.get(u, u), m.get(v, v)))) for u, v in img)
                if im2 not in o:
                    closed = False
    rep['orbits_closed_under_symbreak_generators'] = closed
    # no core of the 20 is a superset of another core image (would make it trivially redundant)
    sub_imgs = {k: orbits[k] for k in SUB}
    contain = []
    for k in SUB:
        Ck = frozenset(((u, v) if u < v else (v, u)) for u, v in cores[k])
        for j in SUB:
            if j == k:
                continue
            if any(img <= Ck for img in sub_imgs[j]):
                contain.append((k, j))
    rep['core_contains_image_of_other_core'] = contain

    rep['subset'] = SUB
    rep['subset_edges_total'] = sum(len(cores[k]) for k in SUB)
    rep['subset_image_clauses_total'] = sum(len(orbits[k]) for k in SUB)
    rep['subset_core_sizes'] = {k: len(cores[k]) for k in SUB}
    rep['subset_orbit_sizes'] = {k: len(orbits[k]) for k in SUB}
    rep['all_core_sizes'] = [len(C) for C in cores]
    rep['n_settings_per_core'] = [len({w[0] for e in C for w in e}) for C in cores]

    img_clauses = {k: [sorted(-ev(u, v) for u, v in img) for img in sorted(orbits[k], key=lambda s: sorted(s))]
                   for k in SUB}
    regen = [list(c) for c in base]
    for k in SUB:
        regen += img_clauses[k]
    nv = max(abs(l) for c in regen for l in c)
    rep['regen_clauses'] = len(regen)
    rep['regen_vars'] = nv

    # ---- compare with the track's minimal CNF (order- and literal-order-insensitive)
    fpath = os.path.join(TRACK, 'proof', 'P4B11_B2_minimal.cnf.gz')
    file_cl = []
    header = None
    with gzip.open(fpath, 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                header = line.split()
                continue
            lits = list(map(int, line.split()))
            assert lits and lits[-1] == 0
            file_cl.append(lits[:-1])
    rep['file_header'] = header
    rep['file_clauses_read'] = len(file_cl)
    A = Counter(tuple(sorted(c)) for c in regen)
    Bc = Counter(tuple(sorted(c)) for c in file_cl)
    rep['file_equals_regen_as_multiset'] = (A == Bc)
    rep['only_in_regen'] = sum((A - Bc).values())
    rep['only_in_file'] = sum((Bc - A).values())
    rep['file_has_duplicate_clauses'] = any(c > 1 for c in Bc.values())
    rep['file_order_identical'] = [tuple(sorted(c)) for c in regen] == [tuple(sorted(c)) for c in file_cl]

    with open(os.path.join(HERE, 'regen_minimal.cnf'), 'w') as f:
        f.write(f'p cnf {nv} {len(regen)}\n')
        for c in regen:
            f.write(' '.join(map(str, c)) + ' 0\n')
    with open(os.path.join(HERE, 'base_and_images.pkl'), 'wb') as f:
        pickle.dump({'base': base, 'img_clauses': img_clauses, 'nv': nv,
                     'evar': {repr(k[1:]): v for k, v in ids.obj2id.items()
                              if isinstance(k, tuple) and k and k[0] == 'e'}}, f)
    with open(os.path.join(HERE, 'orbits.json'), 'w') as f:
        json.dump({'canonical_forms': [[list(map(list, e)) for e in c] for c in canon],
                   'orbit_sizes': [len(o) for o in orbits]}, f)
    rep['seconds'] = round(time.time() - t0, 1)
    with open(os.path.join(HERE, 'build_report.json'), 'w') as f:
        json.dump(rep, f, indent=1)
    print(json.dumps(rep, indent=1))


if __name__ == '__main__':
    main()
