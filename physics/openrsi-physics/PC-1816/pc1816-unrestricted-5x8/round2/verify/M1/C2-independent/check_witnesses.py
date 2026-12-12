#!/usr/bin/env python3
"""Independent re-check of M1's SAT witnesses for claim C2 (verifier's own code, standard library).

For every witness in sat_witness_P5B3_d.json, sat_witness_P5B8_d.json, sat_witness_P6B7_d.json,
sat_witness_P7B6_d.json (and, for comparison, sat_witness_P5B8.json):
  * groups: valid steered-basis Bob settings (T1 vertex; T2 adjacent pair; T3 triangle on three
    settings), number <= B;
  * rules 1-3 of graph_sat on the model graph (C4-free across settings, <= 2 neighbours in any other
    setting, no hexagon between two settings);
  * coverage of all 3^P Alice words, recomputed from the Bob-vector picture: a Bob setting excludes
    a word iff each of its Bob vectors annihilates some ray of the word (s_u annihilates the
    G-neighbours of u, a vector of u^perp annihilates u, perp(u,v) annihilates u and v);
  * lex-leader conditions (symbreak.py's documented generators, re-implemented) on the model graph;
  * the verifier's power-unbounded closure (indep_closure.py) on the cover graph and on the model
    graph, with and without the distinct-ray assumption, core and extended rule sets.
Writes check_witnesses.json.
"""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_closure import ClassClosure  # noqa: E402

TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
FILES = ['sat_witness_P5B3_d.json', 'sat_witness_P5B8_d.json', 'sat_witness_P6B7_d.json',
         'sat_witness_P7B6_d.json', 'sat_witness_P5B8.json']


def canon(u, v):
    u, v = tuple(u), tuple(v)
    return (u, v) if u < v else (v, u)


def nbrs(edges):
    N = {}
    for u, v in edges:
        N.setdefault(u, set()).add(v)
        N.setdefault(v, set()).add(u)
    return N


def rules_123(P, E):
    """Return list of violations of graph_sat rules 1-3 on edge set E (set of canon pairs)."""
    V = [(x, i) for x in range(P) for i in range(3)]
    N = nbrs(E)
    viol = []
    # rule 2: at most 2 neighbours in one other setting
    for u in V:
        for x in range(P):
            if x != u[0] and sum(1 for i in range(3) if (x, i) in N.get(u, ())) == 3:
                viol.append(('rule2', u, x))
    # rule 1: no 4-cycle a-b-c-d-a of distinct vertices (consecutive pairs are edges, hence cross)
    for a in V:
        for b in N.get(a, ()):
            for c in N.get(b, ()):
                if c == a:
                    continue
                for d in N.get(c, ()):
                    if d in (a, b):
                        continue
                    if a in N.get(d, ()):
                        viol.append(('rule1', a, b, c, d))
    # rule 3: no hexagon between two settings
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            if all(canon((x, i), (y, j)) in E for i in range(3) for j in range(3) if j != perm[i]):
                viol.append(('rule3', x, y, perm))
    return viol


def bob_vectors(group, N, E):
    """List of annihilation sets, one per Bob vector, for a steered-basis Bob setting."""
    g = [tuple(u) for u in group]
    if len(g) == 1:
        u = g[0]
        return [set(N.get(u, ())), {u}, {u}], None
    if len(g) == 2:
        u, v = g
        if canon(u, v) not in E or u[0] == v[0]:
            return None, 'T2 pair not adjacent'
        return [set(N.get(u, ())), set(N.get(v, ())), {u, v}], None
    if len(g) == 3:
        if len({w[0] for w in g}) != 3:
            return None, 'T3 not on three settings'
        for a, b in itertools.combinations(g, 2):
            if canon(a, b) not in E:
                return None, 'T3 not a triangle'
        return [set(N.get(u, ())) for u in g], None
    return None, 'bad group size'


def coverage(P, E, groups):
    N = nbrs(E)
    settings = []
    for g in groups:
        bv, err = bob_vectors(g, N, E)
        if err:
            return {'error': err, 'group': g}
        settings.append(bv)
    unc = 0
    first = None
    for t in itertools.product(range(3), repeat=P):
        word = {(x, t[x]) for x in range(P)}
        if not any(all(ann & word for ann in bv) for bv in settings):
            unc += 1
            if first is None:
                first = t
    return {'words': 3 ** P, 'uncovered': unc, 'first_uncovered': first}


def lex_ok(P, E):
    V = [(x, i) for x in range(P) for i in range(3)]
    order = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    xs = [1 if (u, v) in E else 0 for u, v in order]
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
    bad = []
    for k, m in enumerate(gens):
        ys = [1 if canon(m.get(u, u), m.get(v, v)) in E else 0 for u, v in order]
        if xs > ys:          # Python list comparison is lexicographic with 0 < 1
            bad.append(k)
    return {'generators': len(gens), 'violated': bad}


def closure_report(P, E, distinct, extended):
    cl = ClassClosure(P, sorted(E), distinct, extended)
    c = cl.run()
    rep = {'contradiction': c}
    if c is None:
        der = set(canon(u, v) for u, v in cl.derived_cross_orthogonal())
        rep['derived_extra_edges'] = [[list(u), list(v)] for u, v in sorted(der - set(E))]
        rep['merges'] = cl.n_merges
        rep['eigen_flags'] = cl.n_eigen
        s = cl.summary()
        rep['nontrivial_classes'] = s['nontrivial_classes']
        rep['eigen_classes'] = s['eigen_classes']
        if der - set(E):
            rep['rules123_on_derived_graph'] = [list(map(str, v)) for v in rules_123(P, der | set(E))]
    return rep


def main():
    out = {}
    for fn in FILES:
        d = json.load(open(os.path.join(TRACK, fn)))
        P, B = d['P'], d['B']
        recs = []
        for w in d['witnesses']:
            if 'model_edges' not in w:
                recs.append({'note': w})
                continue
            Em = set(canon(u, v) for u, v in w['model_edges'])
            Ec = set(canon(u, v) for u, v in w['cover_edges'])
            rec = {'n_groups': len(w['groups']), 'groups_le_B': len(w['groups']) <= B,
                   'n_model_edges': len(Em), 'n_cover_edges': len(Ec),
                   'cover_subset_of_model': Ec <= Em,
                   'settings_touched_by_model_edges': sorted({u[0] for e in Em for u in e}),
                   'rules123_model': [list(map(str, v)) for v in rules_123(P, Em)],
                   'coverage_cover_edges': coverage(P, Ec, w['groups']),
                   'coverage_model_edges': coverage(P, Em, w['groups']),
                   'lex_model': lex_ok(P, Em),
                   'closure': {}}
            for gname, E in (('cover', Ec), ('model', Em)):
                for distinct in (True, False):
                    for extended in (False, True):
                        key = f'{gname}_{"distinct" if distinct else "nodistinct"}_{"ext" if extended else "core"}'
                        rec['closure'][key] = closure_report(P, E, distinct, extended)
            rec['track_reported_B1_contradiction'] = w.get('B1_closure_contradiction')
            recs.append(rec)
            short = {k: v for k, v in rec.items() if k not in ('closure',)}
            short['closure_contra'] = {k: (v['contradiction']['rule'] if v['contradiction'] else None)
                                       for k, v in rec['closure'].items()}
            short['derived_extra_edges'] = {k: len(v.get('derived_extra_edges', []))
                                            for k, v in rec['closure'].items()}
            print(fn, json.dumps(short), flush=True)
        out[fn] = {'P': P, 'B': B, 'track_closure_params': d.get('closure'), 'witnesses': recs}
    json.dump(out, open(os.path.join(HERE, 'check_witnesses.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
