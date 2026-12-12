#!/usr/bin/env python3
"""Independent re-check of the CNF-encoding part of claim C8 (track B2).

Object under test: the clauses of nonmax/graph_sat.py build(P=4, B=11, E=None, tri_extra=True,
symbreak=False) -- the base model used by exact_cegar4x11.py (lex clauses and cores excluded).
Everything else here is written from scratch (no track script is imported).

Part 1 (exact, exhaustive): the clauses made only of negative edge literals are compared with
rules R1-R3 by a minimal-witness argument.  R1-R3 are monotone (adding edges never repairs a
violation) and a graph violates them iff it contains one of the witnesses
  4-cycle (4 cross edges), star (a vertex joined to all 3 vertices of another setting),
  hexagon (the 6 edges (x,i)-(y,j), j != pi(i), for two settings and a permutation pi).
So the pure-negative clauses encode exactly R1-R3 iff (sound) every clause's edge set violates R1-R3
and (complete) every witness contains the edge set of some clause.  Both are checked over ALL
witnesses and ALL clauses.

Part 2 (randomized, own sampler): (graph, Bob groups) pairs -- random R1-R3-valid graphs with greedy
covers, SAT models under random assumptions, and single/double mutations of both -- are judged by
an independent semantic predicate (Bob outcome vectors and their zero-sets, see `excluded`) and by
the CNF with every edge and group variable fixed by assumptions.  Any disagreement is reported.
"""
import itertools
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'nonmax'))
sys.path.insert(0, NONMAX)

P, B = 4, 11
V = [(x, i) for x in range(P) for i in range(3)]
CROSS = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]


def nbrs(E):
    adj = {u: set() for u in V}
    for u, v in E:
        adj[u].add(v); adj[v].add(u)
    return adj


def rule_violation(E):
    adj = nbrs(E)
    # R1: a 4-cycle exists iff two distinct vertices have >= 2 common neighbours
    for b, d in itertools.combinations(V, 2):
        if len(adj[b] & adj[d]) >= 2:
            return 'R1'
    # R2: a vertex adjacent to a whole other setting
    for u in V:
        for x in range(P):
            if x != u[0] and {(x, 0), (x, 1), (x, 2)} <= adj[u]:
                return 'R2'
    # R3: bipartite graph between two settings contains K33 minus a perfect matching
    for x, y in itertools.combinations(range(P), 2):
        M = [[((y, j) in adj[(x, i)]) for j in range(3)] for i in range(3)]
        for pi in itertools.permutations(range(3)):
            if all(M[i][j] for i in range(3) for j in range(3) if j != pi[i]):
                return 'R3'
    return None


def bob_zero_sets(g, adj):
    """Bob basis of group g: list (one entry per Bob outcome vector) of the Alice outcomes whose
    steered vectors are orthogonal to it."""
    if len(g) == 1:
        (u,) = g
        return [adj[u], {u}, {u}]                 # s_u ; two vectors spanning s_u-perp
    if len(g) == 2:
        u, v = g
        return [adj[u], adj[v], {u, v}]           # s_u, s_v, their common perpendicular
    return [adj[q] for q in g]                    # s_u, s_v, s_w (a triangle)


def semantic(E, groups):
    r = rule_violation(E)
    if r:
        return False, r
    Es = {frozenset(e) for e in E}
    for g in groups:
        if len({q[0] for q in g}) != len(g):
            return False, 'group settings'
        for u, v in itertools.combinations(g, 2):
            if frozenset((u, v)) not in Es:
                return False, 'group needs edge'
    if len(groups) > B:
        return False, 'more than B groups'
    adj = nbrs(E)
    Z = [bob_zero_sets(g, adj) for g in groups]
    for w in itertools.product(range(3), repeat=P):
        W = {(x, w[x]) for x in range(P)}
        if not any(all(z & W for z in zs) for zs in Z):
            return False, 'uncovered word'
    return True, 'ok'


def semantic_table(E, groups):
    """Second, differently coded predicate: README section-2 table form of the exclusion rules
    (T1(u): w contains u and a G-neighbour of u; T2(u,v) = T1(u) | T1(v); T3(u,v,w): each of u,v,w has a
    G-neighbour in w) and edge-count based graph rules."""
    Es = {frozenset(e) for e in E}
    deg_in = {}
    for e in Es:
        a, b = tuple(e)
        deg_in[(a, b[0])] = deg_in.get((a, b[0]), 0) + 1
        deg_in[(b, a[0])] = deg_in.get((b, a[0]), 0) + 1
    # R1 via path counting: number of 2-paths between distinct a, c
    for a, c in itertools.combinations(V, 2):
        cnt = sum(1 for b in V if b not in (a, c) and frozenset((a, b)) in Es and frozenset((b, c)) in Es)
        if cnt >= 2:
            return False, 'R1'
    if any(n >= 3 for n in deg_in.values()):
        return False, 'R2'
    for x, y in itertools.combinations(range(P), 2):
        miss = [(i, j) for i in range(3) for j in range(3) if frozenset(((x, i), (y, j))) not in Es]
        # K33 minus a perfect matching is contained iff the missing pairs are a subset of a perfect matching
        if len(miss) <= 3 and len({i for i, _ in miss}) == len(miss) and len({j for _, j in miss}) == len(miss):
            return False, 'R3'
    if len(groups) > B:
        return False, 'more than B groups'
    for g in groups:
        if len(g) not in (1, 2, 3) or len({q[0] for q in g}) != len(g):
            return False, 'group settings'
        if any(frozenset(p) not in Es for p in itertools.combinations(g, 2)):
            return False, 'group needs edge'

    def nb_in(u, W):
        return any(frozenset((u, w)) in Es for w in W)

    def t1(u, W):
        return u in W and nb_in(u, W)

    for w in itertools.product(range(3), repeat=P):
        W = [(x, w[x]) for x in range(P)]
        hit = False
        for g in groups:
            if len(g) == 1:
                hit = t1(g[0], W)
            elif len(g) == 2:
                hit = t1(g[0], W) or t1(g[1], W)
            else:
                hit = all(nb_in(q, W) for q in g)
            if hit:
                break
        if not hit:
            return False, 'uncovered word'
    return True, 'ok'


def uncovered_count(E, groups):
    adj = nbrs(E)
    Z = [bob_zero_sets(g, adj) for g in groups]
    n = 0
    for w in itertools.product(range(3), repeat=P):
        W = {(x, w[x]) for x in range(P)}
        if not any(all(z & W for z in zs) for zs in Z):
            n += 1
    return n


def all_group_keys():
    keys = [(u,) for u in V] + [tuple(e) for e in CROSS]
    keys += [T for T in itertools.combinations(V, 3) if len({t[0] for t in T}) == 3]
    return keys


def main():
    import graph_sat as GS
    from pysat.solvers import Solver
    out = {}
    t0 = time.time()
    cnf, pool, Vv, cross = GS.build(P, B, None, True, False)
    assert Vv == V and sorted(cross) == sorted(CROSS)
    evar = {frozenset((u, v)): pool.id(('e', min(u, v), max(u, v))) for u, v in CROSS}
    inv = {v: k for k, v in evar.items()}
    gvar = {}
    for u in V:
        gvar[(u,)] = pool.id(('g1', u))
    for u, v in CROSS:
        gvar[(u, v)] = pool.id(('g2', u, v))
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3:
            gvar[T] = pool.id(('g3',) + T)
    assert set(gvar) == set(all_group_keys())

    # ---------------- Part 1: exact equivalence of the pure-negative edge clauses with R1-R3 -------------
    pure = [c for c in cnf.clauses if all(l < 0 and -l in inv for l in c)]
    clause_sets = [frozenset(inv[-l] for l in c) for c in pure]
    unsound = [sorted(map(sorted, s)) for s in clause_sets if rule_violation([tuple(sorted(e)) for e in s]) is None]
    witnesses = []
    for quad in itertools.permutations(V, 4):            # 4-cycles a-b-c-d-a
        a, b, c, d = quad
        es = [(a, b), (b, c), (c, d), (d, a)]
        if all(p[0] != q[0] for p, q in es):
            witnesses.append(('R1', frozenset(frozenset(e) for e in es)))
    for u in V:
        for x in range(P):
            if x != u[0]:
                witnesses.append(('R2', frozenset(frozenset((u, (x, i))) for i in range(3))))
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            witnesses.append(('R3', frozenset(frozenset(((x, i), (y, j))) for i in range(3) for j in range(3)
                                              if j != pi[i])))
    wit = {}
    for kind, s in witnesses:
        wit.setdefault(s, kind)
    cs_set = set(clause_sets)
    incomplete = [(k, sorted(map(sorted, s))) for s, k in wit.items() if not any(c <= s for c in cs_set)]
    exact_match = {k: sum(1 for s, kk in wit.items() if kk == k and s in cs_set) for k in ('R1', 'R2', 'R3')}
    out['part1'] = {'pure_negative_edge_clauses': len(pure), 'distinct_clause_edge_sets': len(cs_set),
                    'witnesses': {k: sum(1 for kk in wit.values() if kk == k) for k in ('R1', 'R2', 'R3')},
                    'witnesses_present_verbatim_as_clauses': exact_match,
                    'unsound_clauses': len(unsound), 'uncovered_witnesses': len(incomplete),
                    'examples_unsound': unsound[:3], 'examples_uncovered': incomplete[:3]}
    print('part1', json.dumps(out['part1']), f'{time.time() - t0:.1f}s', flush=True)

    # also check: every clause that contains an edge literal and is not pure-negative contains a
    # non-edge variable (so no other graph-only constraint hides in the formula)
    graph_only_other = [c for c in cnf.clauses if all(abs(l) in inv for l in c) and not all(l < 0 for l in c)]
    out['part1']['graph_only_clauses_with_positive_literals'] = len(graph_only_other)

    # ---------------- Part 2: randomized semantic comparison --------------------------------------------
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    rng = random.Random(20261206)
    keys = all_group_keys()

    def cnf_accepts(E, groups):
        Es = {frozenset(e) for e in E}
        G = {tuple(sorted(g)) for g in groups}
        ass = [(v if k in Es else -v) for k, v in evar.items()] + [(v if k in G else -v) for k, v in gvar.items()]
        return bool(s.solve(assumptions=ass))

    def random_valid_graph(target):
        E = []
        order = CROSS[:]
        rng.shuffle(order)
        for e in order:
            if len(E) >= target:
                break
            if rule_violation(E + [e]) is None:
                E.append(e)
        return E

    def greedy_cover(E, maxg=40, randomize=0.3):
        adj = nbrs(E)
        Es = {frozenset(e) for e in E}
        valid = [k for k in keys if all(frozenset(p) in Es for p in itertools.combinations(k, 2))]
        words = [frozenset((x, w[x]) for x in range(P)) for w in itertools.product(range(3), repeat=P)]
        unc = set(range(len(words)))
        groups = []
        while unc and len(groups) < maxg:
            scores = []
            for k in valid:
                zs = bob_zero_sets(k, adj)
                n = sum(1 for i in unc if all(z & words[i] for z in zs))
                if n:
                    scores.append((n, k))
            if not scores:
                break
            scores.sort(key=lambda t: -t[0])
            pick = scores[0][1] if rng.random() > randomize else rng.choice(scores[:5])[1]
            zs = bob_zero_sets(pick, adj)
            unc = {i for i in unc if not all(z & words[i] for z in zs)}
            groups.append(pick)
        return groups

    def sat_model():
        lits = list(evar.values()) + list(gvar.values())
        ass = [l if rng.random() < 0.4 else -l for l in rng.sample(lits, rng.randrange(0, 25))]
        if not s.solve(assumptions=ass):
            return None
        m = set(l for l in s.get_model() if l > 0)
        E = [tuple(sorted(tuple(x) for x in k)) for k, v in evar.items() if v in m]
        G = [k for k, v in gvar.items() if v in m]
        return E, G

    def mutate(E, G):
        E, G = list(E), list(G)
        for _ in range(rng.choice([1, 1, 1, 2])):
            r = rng.random()
            if r < 0.2 and E:
                E.remove(rng.choice(E))
            elif r < 0.35:
                e = rng.choice(CROSS)
                if e not in E:
                    E.append(e)
            elif r < 0.6 and G:
                G.remove(rng.choice(G))
            elif r < 0.75:
                G.append(rng.choice(keys))
            elif r < 0.85 and G:
                G[rng.randrange(len(G))] = rng.choice(keys)
            else:          # add a group that is valid for the current graph (stresses the bound B)
                Es = {frozenset(e) for e in E}
                valid = [k for k in keys if all(frozenset(p) in Es for p in itertools.combinations(k, 2))]
                if valid:
                    G.append(rng.choice(valid))
        return sorted(set(tuple(sorted(e)) for e in E)), sorted(set(G))

    stats = {'pairs': 0, 'agree': 0, 'disagree': 0, 'cnf_accept': 0, 'cnf_reject': 0, 'reasons': {},
             'by_source': {}, 'uncovered_hist_rejects': {}, 'with_T3': 0, 'accept_with_T3': 0,
             'accept_exactly_B_groups': 0}
    bad = []

    stats['semantic_pair_disagree'] = 0

    def record(src, E, G):
        ok_s, why = semantic(E, [list(g) for g in G])
        ok_t, why_t = semantic_table(E, [list(g) for g in G])
        if ok_t != ok_s:
            stats['semantic_pair_disagree'] += 1
            bad.append({'src': src, 'kind': 'semantic-vs-table', 'edges': E, 'groups': G, 'zero_sets': ok_s,
                        'table': ok_t, 'why': why, 'why_t': why_t})
        ok_c = cnf_accepts(E, G)
        stats['pairs'] += 1
        stats['cnf_accept' if ok_c else 'cnf_reject'] += 1
        stats['reasons'][why] = stats['reasons'].get(why, 0) + 1
        bs = stats['by_source'].setdefault(src, {'pairs': 0, 'accept': 0})
        bs['pairs'] += 1; bs['accept'] += int(ok_c)
        has3 = any(len(g) == 3 for g in G)
        stats['with_T3'] += has3
        if ok_c and has3:
            stats['accept_with_T3'] += 1
        if ok_c and len(G) == B:
            stats['accept_exactly_B_groups'] += 1
        if why == 'uncovered word':
            n = uncovered_count(E, G)
            key = str(n) if n <= 3 else '>3'
            stats['uncovered_hist_rejects'][key] = stats['uncovered_hist_rejects'].get(key, 0) + 1
        if ok_c == ok_s:
            stats['agree'] += 1
        else:
            stats['disagree'] += 1
            bad.append({'src': src, 'edges': E, 'groups': G, 'cnf': ok_c, 'semantic': ok_s, 'why': why})

    # source A: random valid graphs + greedy covers (+ truncations and mutations)
    nA = 0
    while nA < 500:
        E = random_valid_graph(rng.randrange(6, 22))
        G = greedy_cover(E)
        record('greedy', E, G); nA += 1
        for _ in range(3):
            E2, G2 = mutate(E, G)
            record('greedy_mut', E2, G2); nA += 1
        if len(G) > 2:
            record('greedy_trunc', E, G[:-1]); nA += 1
    # source B: SAT models of the encoding under random assumptions (+ mutations)
    nB = 0
    while nB < 2500:
        m = sat_model()
        if m is None:
            continue
        E, G = m
        E = sorted(tuple(sorted(e)) for e in E)
        record('sat', E, G); nB += 1
        for _ in range(4):
            E2, G2 = mutate(E, G)
            record('sat_mut', E2, G2); nB += 1
    stats['seconds'] = round(time.time() - t0, 1)
    out['part2'] = stats
    out['part2_disagreements'] = bad[:20]
    print('part2', json.dumps(stats), flush=True)
    with open(os.path.join(HERE, 'cnf_semantics_check.json'), 'w') as f:
        json.dump(out, f, indent=1, default=str)


if __name__ == '__main__':
    main()
