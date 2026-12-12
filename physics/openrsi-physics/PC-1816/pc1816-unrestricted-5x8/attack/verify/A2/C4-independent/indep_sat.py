#!/usr/bin/env python3
"""Independent re-encoding of the archived 4x11 steered-basis SAT model (verification of claim C4).

Written from the model's semantics (nonmax/graph_sat.py docstring + cegar.excluded), NOT by
importing graph_sat / cegar / symbreak / the track's scripts.  Only the core lists are read
from the input JSON.

Model on vertices (x,i), x in settings, i in outcomes {0,1,2}:
  edge variables for pairs in different settings (G-adjacency)
  R1  no 4-cycle whose consecutive vertices lie in different settings (C4-free)
  R2  no vertex adjacent to all 3 vertices of another setting
  R3  no "hexagon" between two settings (6 edges = complement of a perfect matching)
  Bob groups: g1(u) any vertex; g2(u,v) needs edge uv; g3(u,v,w) (3 settings) needs the triangle
  at most B groups active
  coverage: every word t (one outcome per setting) is excluded by an active group:
     T1(u) / T2: some served u in t has a neighbour in t
     T3 extra:   active triangle T disjoint from t with every q in T having a neighbour in t
  learned cores: block every image of each core under relabelling settings and outcomes
Symmetry handling options: none | served (some group containing (0,0) is active) | lex
(lex-leader on edge variables with the archived generator set, re-implemented here).
"""
import argparse
import itertools
import json
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def canon(u, v):
    return (u, v) if u < v else (v, u)


def group_elements(P):
    """All relabellings: setting permutation f and outcome permutation per setting."""
    out = []
    for f in itertools.permutations(range(P)):
        for perms in itertools.product(itertools.permutations(range(3)), repeat=P):
            out.append((f, perms))
    return out


def apply(g, u):
    f, perms = g
    return (f[u[0]], perms[u[0]][u[1]])


def orbit(core, G):
    imgs = set()
    for g in G:
        imgs.add(frozenset(canon(apply(g, u), apply(g, v)) for u, v in core))
    return imgs


def load_cores(path):
    st = json.load(open(path))
    return [[(tuple(e[0]), tuple(e[1])) for e in C] for C in st['cores']]


class Model:
    def __init__(self, P, B, card='tot', sym='none'):
        self.P, self.B = P, B
        self.pool = IDPool()
        self.cl = []
        V = [(x, i) for x in range(P) for i in range(3)]
        self.V = V
        self.cross = [canon(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
        self.E = {p: self.pool.id(('E',) + p) for p in self.cross}
        e = self.e
        # R1: C4-free (enumerate ordered 4-cycles, dedupe by edge set)
        seen = set()
        for a, b, c, d in itertools.permutations(V, 4):
            cyc = [(a, b), (b, c), (c, d), (d, a)]
            if any(x[0] == y[0] for x, y in cyc):
                continue
            key = frozenset(canon(x, y) for x, y in cyc)
            if key in seen:
                continue
            seen.add(key)
            self.cl.append([-e(x, y) for x, y in key])
        self.n_c4 = len(seen)
        # R2
        for u in V:
            for x in range(P):
                if x != u[0]:
                    self.cl.append([-e(u, (x, j)) for j in range(3)])
        # R3
        for x in range(P):
            for y in range(x + 1, P):
                for p in itertools.permutations(range(3)):
                    self.cl.append([-e((x, i), (y, j)) for i in range(3) for j in range(3) if j != p[i]])
        # groups
        self.groups = []  # (var, members tuple)
        for u in V:
            self.groups.append((self.pool.id(('G1', u)), (u,)))
        for (u, v) in self.cross:
            gv = self.pool.id(('G2', u, v))
            self.groups.append((gv, (u, v)))
            self.cl.append([-gv, e(u, v)])
        for T in itertools.combinations(V, 3):
            if len({t[0] for t in T}) != 3:
                continue
            gv = self.pool.id(('G3',) + T)
            self.groups.append((gv, T))
            for u, v in itertools.combinations(T, 2):
                self.cl.append([-gv, e(u, v)])
        self.containing = {u: [gv for gv, mem in self.groups if u in mem] for u in V}
        gl = [gv for gv, _ in self.groups]
        enc = {'tot': EncType.totalizer, 'seq': EncType.seqcounter, 'sn': EncType.sortnetwrk,
               'kmtot': EncType.kmtotalizer}[card]
        cc = CardEnc.atmost(lits=gl, bound=B, vpool=self.pool, encoding=enc)
        self.cl.extend(cc.clauses)
        # coverage
        tri = [(gv, mem) for gv, mem in self.groups if len(mem) == 3]
        for t in itertools.product(range(3), repeat=P):
            word = [(x, t[x]) for x in range(P)]
            ws = set(word)
            alts = []
            for u in word:
                c = self.pool.id(('C', t, u))
                alts.append(c)
                self.cl.append([-c] + self.containing[u])
                self.cl.append([-c] + [e(u, w) for w in word if w[0] != u[0]])
            for gv, T in tri:
                if ws & set(T):
                    continue
                d = self.pool.id(('D', t, T))
                alts.append(d)
                self.cl.append([-d, gv])
                for q in T:
                    self.cl.append([-d] + [e(q, w) for w in word if w[0] != q[0]])
            self.cl.append(alts)
        # symmetry handling
        if sym == 'served':
            self.cl.append(list(self.containing[(0, 0)]))
        elif sym == 'lex':
            self.add_lex()
        elif sym == 'lexrev':
            self.add_lex(order=self.cross[::-1])
        elif sym == 'lexperm':
            import random
            order = list(self.cross)
            random.Random(12345).shuffle(order)
            self.add_lex(order=order)

    def e(self, u, v):
        return self.E[canon(u, v)]

    def add_lex(self, order=None):
        """x <=_lex sigma(x) for each generator (involutions), edge order = combinations order
        (or a given order: any fixed order gives a valid lex-leader constraint)."""
        if order is None:
            order = self.cross  # canon pairs in itertools.combinations(V, 2) order
        gens = []
        for x in range(self.P):
            for i in range(2):
                gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
        for x in range(self.P - 1):
            m = {}
            for i in range(3):
                m[(x, i)] = (x + 1, i)
                m[(x + 1, i)] = (x, i)
            gens.append(m)
        for k, m in enumerate(gens):
            s = lambda w: m.get(w, w)
            xs = [self.e(u, v) for u, v in order]
            ys = [self.e(s(u), s(v)) for u, v in order]
            # eq[j] true => prefix 0..j-1 equal; enforce x_j <= y_j when eq[j]
            eq_prev = None
            for j, (a, b) in enumerate(zip(xs, ys)):
                if a == b:
                    continue
                if eq_prev is None:
                    self.cl.append([-a, b])
                else:
                    self.cl.append([-eq_prev, -a, b])
                eq = self.pool.id(('LEXEQ', k, j))
                # eq <- eq_prev and (a == b)   (only the direction needed for soundness of the
                # lex constraint is that eq is forced true when the prefix is equal)
                if eq_prev is None:
                    self.cl.append([eq, a, b])
                    self.cl.append([eq, -a, -b])
                else:
                    self.cl.append([-eq_prev, eq, a, b])
                    self.cl.append([-eq_prev, eq, -a, -b])
                eq_prev = eq

    def block_orbit(self, imgs, guard=None):
        n = 0
        for img in imgs:
            c = [-self.E[p] for p in img]
            if guard is not None:
                c = [-guard] + c
            self.cl.append(c)
            n += 1
        return n


# ---------------- independent certificate check of a SAT model ----------------

def check_solution(P, B, edges, groups, blocked_orbits):
    """Exact combinatorial check of a decoded solution.  Returns list of violations."""
    bad = []
    E = set(edges)
    V = [(x, i) for x in range(P) for i in range(3)]
    adj = {u: set() for u in V}
    for u, v in E:
        assert u[0] != v[0]
        adj[u].add(v)
        adj[v].add(u)
    # R1
    for a, b, c, d in itertools.permutations(V, 4):
        if b in adj[a] and c in adj[b] and d in adj[c] and a in adj[d]:
            bad.append(('C4', a, b, c, d))
            break
    # R2
    for u in V:
        for x in range(P):
            if x != u[0] and all((x, j) in adj[u] for j in range(3)):
                bad.append(('deg3', u, x))
    # R3
    for x in range(P):
        for y in range(x + 1, P):
            for p in itertools.permutations(range(3)):
                if all((y, j) in adj[(x, i)] for i in range(3) for j in range(3) if j != p[i]):
                    bad.append(('hex', x, y, p))
    # groups
    if len(groups) > B:
        bad.append(('too many groups', len(groups)))
    for g in groups:
        for u, v in itertools.combinations(g, 2):
            if v not in adj[u]:
                bad.append(('group without edge', g))
    # coverage (cegar.excluded semantics written afresh)
    for t in itertools.product(range(3), repeat=P):
        ts = {(x, t[x]) for x in range(P)}
        nb = lambda q: bool(adj[q] & ts)
        ok = False
        for g in groups:
            if len(g) == 1:
                ok = g[0] in ts and nb(g[0])
            elif len(g) == 2:
                ok = any(q in ts and nb(q) for q in g)
            else:
                ok = all(nb(q) for q in g)
            if ok:
                break
        if not ok:
            bad.append(('uncovered', t))
            break
    # blocked cores
    Ef = frozenset(E)
    for name, imgs in blocked_orbits.items():
        for img in imgs:
            if img <= Ef:
                bad.append(('contains image of core', name))
                break
    return bad


def decode(model_lits, M):
    ms = set(l for l in model_lits if l > 0)
    edges = [p for p in M.cross if M.E[p] in ms]
    groups = [mem for gv, mem in M.groups if gv in ms]
    return edges, groups
