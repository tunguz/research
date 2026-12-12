#!/usr/bin/env python3
"""Independent check (verifier of claim C2, track M2): do the rule families R1', R2, R3', Q1-Q5
emitted by the track's cmodel.build coincide EXACTLY with the rules as stated in the claim?
And are the archived rules (nonmax/graph_sat.py: C4-free, <=2 neighbours, no hexagon) exactly
the all-c=0 specialisation?

My own generator below is written from the mathematical statements only (it does not reuse the
track's loops).  Clauses are compared as sets of frozensets of signed variable NAMES, so variable
numbering is irrelevant.  The track's modules are only imported to obtain the CNF under test
(bytecode writing disabled so nothing is written into the track's folder).
"""
import itertools
import json
import os
import sys

sys.dont_write_bytecode = True
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
OUT = os.path.dirname(os.path.abspath(__file__))


def key(u, v):
    return (u, v) if u < v else (v, u)


def E(u, v):
    return ('e',) + key(u, v)


def C(u, v):
    return ('c',) + key(u, v)


def my_rules(P, coinc=True):
    """Return dict family -> set of clauses (frozenset of (sign, name))."""
    V = [(x, i) for x in range(P) for i in range(3)]
    fam = {k: set() for k in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')}

    def cl(*lits):
        return frozenset(lits)

    # R1': every 4-cycle (4 distinct vertices, cyclically consecutive ones in different settings)
    seen = set()
    for a, b, c, d in itertools.permutations(V, 4):
        cyc = (a, b, c, d)
        if any(cyc[k][0] == cyc[(k + 1) % 4][0] for k in range(4)):
            continue
        # canonical form of the undirected cycle: edge set
        edges = frozenset(frozenset((cyc[k], cyc[(k + 1) % 4])) for k in range(4))
        if edges in seen:
            continue
        seen.add(edges)
        lits = [(-1, E(cyc[k], cyc[(k + 1) % 4])) for k in range(4)]
        if coinc:
            if a[0] != c[0]:
                lits.append((+1, C(a, c)))
            if b[0] != d[0]:
                lits.append((+1, C(b, d)))
        fam['R1'].add(cl(*lits))
    # R2
    for u in V:
        for y in range(P):
            if y != u[0]:
                fam['R2'].add(cl(*[(-1, E(u, (y, j))) for j in range(3)]))
    # R3'
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            hexa = [(-1, E((x, i), (y, j))) for i in range(3) for j in range(3) if j != pi[i]]
            if coinc:
                for i in range(3):
                    fam['R3'].add(cl(*(hexa + [(+1, C((x, i), (y, pi[i])))])))
            else:
                fam['R3'].add(cl(*hexa))
    if coinc:
        for u, v in itertools.combinations(V, 2):
            if u[0] == v[0]:
                continue
            fam['Q1'].add(cl((-1, C(u, v)), (-1, E(u, v))))
            for w in V:
                if w[0] in (u[0], v[0]):
                    continue
                fam['Q4'].add(cl((-1, C(u, v)), (-1, E(u, w)), (+1, E(v, w))))
                fam['Q4'].add(cl((-1, C(u, v)), (+1, E(u, w)), (-1, E(v, w))))
        for u in V:
            for y in range(P):
                if y == u[0]:
                    continue
                for j, k in itertools.combinations(range(3), 2):
                    fam['Q2'].add(cl((-1, C(u, (y, j))), (-1, C(u, (y, k)))))
        for u, v, w in itertools.permutations(V, 3):
            if len({u[0], v[0], w[0]}) == 3:
                fam['Q3'].add(cl((-1, C(u, v)), (-1, C(v, w)), (+1, C(u, w))))
        for x, y in itertools.combinations(range(P), 2):
            pairs = [(i, j) for i in range(3) for j in range(3)]
            for (i, j), (i2, j2) in itertools.combinations(pairs, 2):
                if i == i2 or j == j2:
                    continue
                i3, j3 = 3 - i - i2, 3 - j - j2
                fam['Q5'].add(cl((-1, C((x, i), (y, j))), (-1, C((x, i2), (y, j2))), (+1, C((x, i3), (y, j3)))))
    return fam


def track_rules(P, coinc=True):
    sys.path.insert(0, TRACK)
    import cmodel as M
    clauses, pool, info = M.build(P, 3, coinc=coinc, card=False)
    name = {vid: obj for obj, vid in pool.obj2id.items()}
    fam = {}
    raw_counts = {}
    for cl, t in zip(clauses, info['tags']):
        if t not in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5'):
            continue
        raw_counts[t] = raw_counts.get(t, 0) + 1
        lits = []
        for l in cl:
            nm = name[abs(l)]
            assert nm[0] in ('e', 'c'), nm
            nm = (nm[0],) + key(tuple(nm[1]), tuple(nm[2]))
            lits.append((1 if l > 0 else -1, nm))
        fam.setdefault(t, set()).add(frozenset(lits))
    return fam, raw_counts


def archived_rules(P):
    sys.path.insert(0, NONMAX)
    import graph_sat as GS
    cnf, pool, V, cross = GS.build(P=P, B=3, tri_extra=True, symbreak=False)
    name = {vid: obj for obj, vid in pool.obj2id.items()}
    out = set()
    for cl in cnf.clauses:
        nms = [name.get(abs(l)) for l in cl]
        if all(l < 0 for l in cl) and all(isinstance(nm, tuple) and nm[0] == 'e' for nm in nms):
            out.add(frozenset((-1, ('e',) + key(tuple(nm[1]), tuple(nm[2]))) for nm in nms))
    return out


def main():
    res = {}
    for P in (3, 4, 5):
        mine = my_rules(P, coinc=True)
        theirs, raw = track_rules(P, coinc=True)
        r = {}
        for t in mine:
            a, b = mine[t], theirs.get(t, set())
            r[t] = {'mine': len(a), 'track_distinct': len(b), 'track_raw': raw.get(t, 0),
                    'missing_in_track': len(a - b), 'extra_in_track': len(b - a)}
        # all-c=0 specialisation: drop every clause containing a negative c literal (satisfied),
        # delete positive c literals from the rest; compare with archived graph_sat rules
        spec = set()
        for t in mine:
            for clause in mine[t]:
                if any(s < 0 and nm[0] == 'c' for s, nm in clause):
                    continue
                spec.add(frozenset((s, nm) for s, nm in clause if nm[0] != 'c'))
        arch = archived_rules(P)
        mine0 = set().union(*my_rules(P, coinc=False).values())
        theirs0, _ = track_rules(P, coinc=False)
        theirs0 = set().union(*theirs0.values())
        r['c0_specialisation_vs_archived'] = {'spec': len(spec), 'archived': len(arch),
                                              'spec_minus_arch': len(spec - arch), 'arch_minus_spec': len(arch - spec)}
        r['coinc_false_track_vs_archived'] = {'track': len(theirs0), 'archived': len(arch),
                                              'diff': len(theirs0 ^ arch), 'mine_c0_vs_arch_diff': len(mine0 ^ arch)}
        res[P] = r
        print(P, json.dumps(r), flush=True)
    ok = all(v['missing_in_track'] == 0 and v['extra_in_track'] == 0
             for P in res for t, v in res[P].items() if t in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5'))
    ok = ok and all(res[P]['c0_specialisation_vs_archived']['spec_minus_arch'] == 0 and
                    res[P]['c0_specialisation_vs_archived']['arch_minus_spec'] == 0 and
                    res[P]['coinc_false_track_vs_archived']['diff'] == 0 for P in res)
    res['all_match'] = ok
    json.dump(res, open(os.path.join(OUT, 'encoding_compare.json'), 'w'), indent=1, default=str)
    print('ALL MATCH' if ok else 'MISMATCH')


if __name__ == '__main__':
    main()
