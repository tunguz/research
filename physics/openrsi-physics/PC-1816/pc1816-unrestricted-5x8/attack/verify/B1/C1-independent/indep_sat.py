#!/usr/bin/env python3
"""Independent re-encoding of the steered-basis SAT model (written from the model description,
not importing nonmax/graph_sat.py, nonmax/symbreak.py, nonmax/cegar.py or the track's scripts).

Model (P Alice settings with 3 outcomes each, at most B Bob 'steered-basis' groups):
  edge variables e(u,v) for vertices u=(x,i), v=(y,j) with x != y   (G-adjacency, i.e. s_u ⊥ s_v)
  rule 1: no 4-cycle u1-u2-u3-u4-u1 whose 4 consecutive pairs are cross-setting
  rule 2: no vertex adjacent to all 3 vertices of another setting
  rule 3: for settings x<y, the 6 pairs off a perfect matching are not all edges
  groups: T1(u) for each vertex; T2(u,v) for each cross pair (needs edge); T3(u,v,w) for triples in
          3 distinct settings (needs the 3 edges); at most B groups in total
  exclusion of an Alice word w (one outcome per setting):
     some served vertex u in w has a neighbour in w, OR
     some chosen T3 disjoint from w has each of its 3 vertices adjacent to some vertex of w
  every one of the 3^P words must be excluded.
Blocking: for each given edge set C, every image of C under (injective setting relabelling) x
(outcome permutation per setting) is forbidden as a subset of the edges.
Symmetry breaking (optional): lex-leader constraints x <=_lex x∘sigma for a chosen generator family
and edge order (here: ALL outcome transpositions and ALL setting transpositions, edge order chosen by
--order), which is sound because the projection of the solution set onto the edge variables is
invariant under the relabelling group.
"""
import argparse
import itertools
import json
import sys
import time


class Pool:
    def __init__(self):
        self.top = 0
        self.m = {}

    def v(self, key):
        if key not in self.m:
            self.top += 1
            self.m[key] = self.top
        return self.m[key]

    def fresh(self):
        self.top += 1
        return self.top


def key_edge(u, v):
    return ('E',) + (tuple(sorted((u, v))))


def atmost_seq(lits, k, pool):
    """Sinz sequential counter, my own implementation: sum(lits) <= k."""
    n = len(lits)
    cls = []
    if k >= n:
        return cls
    if k == 0:
        return [[-l] for l in lits]
    s = [[pool.fresh() for _ in range(k)] for _ in range(n)]
    # s[i][j] true if at least j+1 of lits[0..i] are true
    cls.append([-lits[0], s[0][0]])
    for j in range(1, k):
        cls.append([-s[0][j]])
    for i in range(1, n):
        cls.append([-lits[i], s[i][0]])
        cls.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            cls.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            cls.append([-s[i - 1][j], s[i][j]])
        cls.append([-lits[i], -s[i - 1][k - 1]])
    return cls


def build_clean(P, B, pool, card='seq'):
    """Same as build but with the T3 neighbour clause restricted to cross-setting pairs."""
    V = [(x, i) for x in range(P) for i in range(3)]
    cls = []
    E = lambda u, v: pool.v(key_edge(u, v))
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    for u, v in cross:
        E(u, v)
    seen = set()
    for a, b, c, d in itertools.permutations(V, 4):
        cyc = [(a, b), (b, c), (c, d), (d, a)]
        if any(p[0] == q[0] for p, q in cyc):
            continue
        es = frozenset(frozenset(e) for e in cyc)
        if es in seen:
            continue
        seen.add(es)
        cls.append([-E(p, q) for p, q in cyc])
    n_c4 = len(seen)
    for u in V:
        for y in range(P):
            if y != u[0]:
                cls.append([-E(u, (y, j)) for j in range(3)])
    for x in range(P):
        for y in range(x + 1, P):
            for pi in itertools.permutations(range(3)):
                cls.append([-E((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]])
    G1 = {u: pool.v(('T1', u)) for u in V}
    G2 = {}
    for u, v in cross:
        g = pool.v(('T2', u, v))
        G2[(u, v)] = g
        cls.append([-g, E(u, v)])
    G3 = {}
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) != 3:
            continue
        g = pool.v(('T3',) + T)
        G3[T] = g
        for p, q in itertools.combinations(T, 2):
            cls.append([-g, E(p, q)])
    S = {u: pool.v(('S', u)) for u in V}
    for u in V:
        gs = [G1[u]] + [g for (p, q), g in G2.items() if u in (p, q)] + [g for T, g in G3.items() if u in T]
        cls.append([-S[u]] + gs)
    allg = list(G1.values()) + list(G2.values()) + list(G3.values())
    if card == 'seq':
        cls += atmost_seq(allg, B, pool)
    else:
        from pysat.card import CardEnc, EncType
        from pysat.formula import IDPool
        ip = IDPool(start_from=pool.top + 1)
        enc = CardEnc.atmost(lits=allg, bound=B, vpool=ip, encoding=EncType.totalizer)
        cls += enc.clauses
        pool.top = max(pool.top, ip.top)
    for t in itertools.product(range(3), repeat=P):
        w = [(x, t[x]) for x in range(P)]
        ws = set(w)
        lits = []
        for u in w:
            c = pool.fresh()
            lits.append(c)
            cls.append([-c, S[u]])
            cls.append([-c] + [E(u, z) for z in w if z != u])
        for T, g in G3.items():
            if ws & set(T):
                continue
            d = pool.fresh()
            lits.append(d)
            cls.append([-d, g])
            for q in T:
                cls.append([-d] + [E(q, z) for z in w if z[0] != q[0]])
        cls.append(lits)
    return cls, V, cross, G1, G2, G3, S, n_c4


def images(C, P):
    parts = sorted({u[0] for e in C for u in e})
    out = set()
    for f in itertools.permutations(range(P), len(parts)):
        fm = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            pm = dict(zip(parts, perms))
            img = frozenset(frozenset(((fm[u[0]], pm[u[0]][u[1]]), (fm[v[0]], pm[v[0]][v[1]]))) for u, v in C)
            out.add(img)
    return out


def lex_clauses(xs, ys, pool):
    cls = []
    n = len(xs)
    a = [pool.fresh() for _ in range(n + 1)]
    cls.append([a[0]])
    for k in range(n):
        x, y = xs[k], ys[k]
        if x == y:
            cls.append([-a[k], a[k + 1]])
            continue
        cls.append([-a[k], -x, y])                 # prefix equal -> x_k <= y_k
        cls.append([-a[k], x, y, a[k + 1]])        # both false -> continue
        cls.append([-a[k], -x, -y, a[k + 1]])      # both true  -> continue
    return cls


def symbreak(P, pool, cross, order):
    E = lambda u, v: pool.v(key_edge(u, v))
    if order == 'rev':
        edges = sorted(cross, key=lambda e: (e[1], e[0]), reverse=True)
    elif order == 'pairs':
        edges = sorted(cross, key=lambda e: (e[0][0], e[1][0], e[0][1], e[1][1]))
    else:
        edges = list(cross)
    xs = [E(u, v) for u, v in edges]
    gens = []
    for x in range(P):
        for i, j in itertools.combinations(range(3), 2):
            gens.append({(x, i): (x, j), (x, j): (x, i)})
    for x, y in itertools.combinations(range(P), 2):
        m = {}
        for i in range(3):
            m[(x, i)] = (y, i)
            m[(y, i)] = (x, i)
        gens.append(m)
    cls = []
    for m in gens:
        s = lambda w: m.get(w, w)
        ys = [E(s(u), s(v)) for u, v in edges]
        cls += lex_clauses(xs, ys, pool)
    return cls, len(gens)


def load_sets(spec):
    """spec: path[:i,j,k]  -> list of edge sets"""
    if ':' in spec:
        path, sel = spec.split(':')
        idx = [int(t) for t in sel.split(',') if t]
    else:
        path, idx = spec, None
    cores = json.load(open(path))['cores']
    if idx is None:
        idx = list(range(len(cores)))
    return [[(tuple(e[0]), tuple(e[1])) for e in cores[k]] for k in idx], idx


def check_model(edges, groups, P, blocked_imgs):
    """independent semantic check of a SAT model."""
    es = {frozenset(e) for e in edges}
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    V = [(x, i) for x in range(P) for i in range(3)]
    probs = []
    # rule 2
    for u in V:
        for y in range(P):
            if y != u[0] and all(frozenset((u, (y, j))) in es for j in range(3)):
                probs.append(('rule2', u, y))
    # rule 1
    for a, b, c, d in itertools.permutations(V, 4):
        cyc = [(a, b), (b, c), (c, d), (d, a)]
        if all(frozenset(e) in es for e in cyc):
            probs.append(('rule1', a, b, c, d))
            break
    # rule 3
    for x in range(P):
        for y in range(x + 1, P):
            for pi in itertools.permutations(range(3)):
                if all(frozenset(((x, i), (y, j))) in es for i in range(3) for j in range(3) if j != pi[i]):
                    probs.append(('rule3', x, y, pi))
    # groups need edges
    for g in groups:
        for p, q in itertools.combinations(g, 2):
            if frozenset((p, q)) not in es:
                probs.append(('group-edge', g))
    if len(groups) > 11:
        probs.append(('too many groups', len(groups)))
    # coverage
    unc = 0
    for t in itertools.product(range(3), repeat=P):
        w = [(x, t[x]) for x in range(P)]
        ws = set(w)
        nb = lambda q: bool(adj.get(q, set()) & ws)
        ok = False
        for g in groups:
            # Bob basis kills word iff every Bob vector is orthogonal to some steered vector in w
            if len(g) == 1:
                u = g[0]
                ok = ok or (u in ws and nb(u))
            elif len(g) == 2:
                u, v = g
                ok = ok or (nb(u) and nb(v) and (u in ws or v in ws))
            else:
                ok = ok or all(nb(q) for q in g)
        if not ok:
            unc += 1
    if unc:
        probs.append(('uncovered words', unc))
    # blocked images
    hits = 0
    for img in blocked_imgs:
        if img <= es:
            hits += 1
    if hits:
        probs.append(('contains blocked image', hits))
    return probs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--sets', action='append', default=[], help='state.json[:i,j,...]')
    ap.add_argument('--solver', default='glucose4')
    ap.add_argument('--card', default='seq')
    ap.add_argument('--sb', default='rev', help='none | rev | pairs | plain')
    ap.add_argument('--out', default=None)
    ap.add_argument('--dimacs', default=None)
    a = ap.parse_args()
    t0 = time.time()
    pool = Pool()
    cls, V, cross, G1, G2, G3, S, n_c4 = build_clean(a.P, a.B, pool, a.card)
    nbase = len(cls)
    ngens = 0
    if a.sb != 'none':
        sbc, ngens = symbreak(a.P, pool, cross, a.sb)
        cls += sbc
    nsb = len(cls) - nbase
    allsets = []
    for spec in a.sets:
        sets, idx = load_sets(spec)
        allsets += [(spec, k, C) for k, C in zip(idx, sets)]
    blocked = set()
    for spec, k, C in allsets:
        blocked |= images(C, a.P)
    E = lambda u, v: pool.v(key_edge(u, v))
    for img in blocked:
        cls.append([-E(*tuple(e)) for e in img])
    info = {'P': a.P, 'B': a.B, 'solver': a.solver, 'card': a.card, 'sb': a.sb, 'n_sets': len(allsets),
            'sets': [(s, k) for s, k, _ in allsets], 'n_c4_clauses': n_c4, 'base_clauses': nbase,
            'sb_clauses': nsb, 'sb_generators': ngens, 'distinct_blocking_clauses': len(blocked),
            'vars': pool.top, 'clauses': len(cls), 'build_s': round(time.time() - t0, 1)}
    print(json.dumps(info), flush=True)
    if a.dimacs:
        with open(a.dimacs, 'w') as f:
            f.write(f'p cnf {pool.top} {len(cls)}\n')
            for c in cls:
                f.write(' '.join(map(str, c)) + ' 0\n')
    from pysat.solvers import Solver
    t1 = time.time()
    with Solver(name=a.solver, bootstrap_with=cls) as s:
        ok = s.solve()
        info['result'] = 'SAT' if ok else 'UNSAT'
        info['solve_s'] = round(time.time() - t1, 1)
        if ok:
            mdl = set(l for l in s.get_model() if l > 0)
            edges = [(u, v) for u, v in cross if E(u, v) in mdl]
            groups = [[u] for u in V if G1[u] in mdl] + [list(k) for k, g in G2.items() if g in mdl] + \
                     [list(k) for k, g in G3.items() if g in mdl]
            info['model_edges'] = edges
            info['model_groups'] = groups
            info['model_check_problems'] = check_model(edges, groups, a.P, blocked)
    print(json.dumps({k: v for k, v in info.items() if k != 'sets'}), flush=True)
    if a.out:
        json.dump(info, open(a.out, 'w'), indent=1, default=list)


if __name__ == '__main__':
    main()
