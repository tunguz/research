#!/usr/bin/env python3
"""Steered-basis model WITH coincident rays (track M2, round 2).

Objects.  P Alice settings, vertices (x, i).  K = G^{-1} is Hermitian positive definite and every
setting x is a K-orthonormal basis X_{x,0}, X_{x,1}, X_{x,2} of C^3 (steered vectors).  For every
pair u, v of vertices in DIFFERENT settings two Boolean variables are used:
    e(u, v)  :  u^* v = 0          (G-adjacency, Hermitian orthogonality of steered vectors)
    c(u, v)  :  u = lambda v       (coincident rays; NEW -- the old model forced c = 0)
A coincidence class (equivalence class of c) contains at most one vertex per setting.

Valid rules (necessary for every configuration; proofs in results.json / the track report):
  R2  at most two neighbours of u in any other setting               (three span C^3)
  R1' 4-cycle a-b-c-d (consecutive vertices in different settings)  =>  c(a,c) or c(b,d)
      (two independent vectors have a unique common perpendicular; c of a same-setting pair is
       impossible and is dropped from the clause, so e.g. a, c in one setting => c(b, d))
  R3' hexagon between settings x, y with permutation pi              =>  c(x_i, y_pi(i)) for all i
      (pole rule: x_i ~ K y_pi(i); K-orthogonality of x then forces y to be an eigenbasis of K)
  Q1  c(u,v) => not e(u,v)                     Q2  c(u,v) and c(u,v') impossible (v != v', one setting)
  Q3  c(u,v), c(v,w) => c(u,w)                 Q4  c(u,v) => (e(u,w) <=> e(v,w)) for w in a third setting
  Q5  c(x_i,y_j), c(x_i',y_j') (i!=i', j!=j') => c(x_i'',y_j'')   (K-orthogonal complements)

Bob settings (steered-basis types), anchored at vertices:
  T1(u)      {u^, two vectors spanning u^perp}
  T2(u,v)    {u^, v^, (u x v)^*}       u, v in different settings, e(u,v)
  T3(u,v,w)  {u^, v^, w^}              ANY three vertices with pairwise recorded orthogonality
Credited exclusions (definition of the model, implemented literally in `excluded` below):
  recorded orthogonality of classes A, B: some a in A, b in B lie in different settings and e(a,b);
  outcome "ray of class A" has a credited zero with vertex n iff A, class(n) recorded orthogonal;
  a perp vector of T1(u) has credited zeros with class(u); the perp vector of T2(u,v) with
  class(u) and class(v).  A Bob setting excludes a word iff every outcome has a credited zero
  with some vertex of the word.  (Same-setting orthogonality between two singleton classes is
  NOT credited, exactly as in the original model.)

CNF (build): the encoding is exact for this semantics (served-ness propagates along c; the
same-setting orthogonality s(q, n) that a coincidence can induce is an auxiliary OR of its
witnesses c(q,r) & e(r,n) or c(n,r) & e(q,r)).  With coinc=False all c are absent and the model
is the archived nonmax/graph_sat.py model (tri_extra=True, no served-vertex unit).
"""
import itertools

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def vk(u, v):
    u, v = tuple(u), tuple(v)
    return (u, v) if u < v else (v, u)


def verts(P):
    return [(x, i) for x in range(P) for i in range(3)]


def all_triples(P, general):
    V = verts(P)
    out = []
    for T in itertools.combinations(V, 3):
        if not general and len({t[0] for t in T}) < 3:
            continue
        out.append(T)
    return out


def build(P, B, coinc=True, tri_extra=True, general_t3=True, card=True, word_selectors=False, q6=False):
    """Return (clauses, pool, info).  info['tags'][k] names the family of clause k."""
    V = verts(P)
    pool = IDPool()
    clauses, tags = [], []

    def add(cl, tag):
        clauses.append(list(cl))
        tags.append(tag)

    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    same = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] == v[0]]

    def e(u, v):
        return pool.id(('e',) + vk(u, v))

    def c(u, v):
        assert coinc
        return pool.id(('c',) + vk(u, v))

    for u, v in cross:
        e(u, v)
    if coinc:
        for u, v in cross:
            c(u, v)

    def cl_or_drop(u, v):
        """literal c(u,v) if it can be true, else None (same setting)."""
        if u[0] == v[0] or not coinc:
            return None
        return c(u, v)

    # R1' (C4)
    for quad in itertools.combinations(V, 4):
        a, b, cc, d = quad
        for cyc in ((a, b, cc, d), (a, b, d, cc), (a, cc, b, d)):
            p, q, r, s = cyc
            pairs = [(p, q), (q, r), (r, s), (s, p)]
            if all(x[0] != y[0] for x, y in pairs):
                cl = [-e(x, y) for x, y in pairs]
                for z in (cl_or_drop(p, r), cl_or_drop(q, s)):
                    if z is not None:
                        cl.append(z)
                add(cl, 'R1')
    # R2
    for u in V:
        for x in range(P):
            if x != u[0]:
                add([-e(u, (x, i)) for i in range(3)], 'R2')
    # R3'
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            hexa = [-e((x, i), (y, j)) for i in range(3) for j in range(3) if j != perm[i]]
            if coinc:
                for i in range(3):
                    add(hexa + [c((x, i), (y, perm[i]))], 'R3')
            else:
                add(hexa, 'R3')
    if coinc:
        for u, v in cross:                                   # Q1
            add([-c(u, v), -e(u, v)], 'Q1')
        for u in V:                                          # Q2
            for y in range(P):
                if y == u[0]:
                    continue
                for j, k in itertools.combinations(range(3), 2):
                    add([-c(u, (y, j)), -c(u, (y, k))], 'Q2')
        for u, v, w in itertools.permutations(V, 3):         # Q3 (all orders; duplicates harmless)
            if len({u[0], v[0], w[0]}) == 3 and u < w:
                add([-c(u, v), -c(v, w), c(u, w)], 'Q3')
        for u, v in cross:                                   # Q4
            for w in V:
                if w[0] in (u[0], v[0]):
                    continue
                add([-c(u, v), -e(u, w), e(v, w)], 'Q4')
                add([-c(u, v), e(u, w), -e(v, w)], 'Q4')
        for x, y in itertools.combinations(range(P), 2):    # Q5
            for i, i2 in itertools.permutations(range(3), 2):
                i3 = 3 - i - i2
                for j, j2 in itertools.permutations(range(3), 2):
                    j3 = 3 - j - j2
                    if (i, j) < (i2, j2):
                        add([-c((x, i), (y, j)), -c((x, i2), (y, j2)), c((x, i3), (y, j3))], 'Q5')

    if coinc and q6:                                         # Q6 (optional; valid, not used in the proofs)
        # crossed consistency: c(u,v), c(w2,w) with u,w2 in x and v,w in y  =>  e(u,w) <=> e(v,w2)
        for x, y in itertools.combinations(range(P), 2):
            for i, j in itertools.product(range(3), repeat=2):
                u, v = (x, i), (y, j)
                for i2 in range(3):
                    for j2 in range(3):
                        if i2 == i or j2 == j:
                            continue
                        w2, w = (x, i2), (y, j2)
                        add([-c(u, v), -c(w2, w), -e(u, w), e(v, w2)], 'Q6')
                        add([-c(u, v), -c(w2, w), e(u, w), -e(v, w2)], 'Q6')
    # same-setting orthogonality induced by coincidences: s(q,n) -> OR witnesses
    def s(q, n):
        return pool.id(('s',) + vk(q, n))

    if coinc:
        for q, n in same:
            wit = []
            for r in V:
                if r[0] == q[0]:
                    continue
                for a, b in ((q, n), (n, q)):
                    z = pool.id(('sz', a, r, b))
                    wit.append(z)
                    add([-z, c(a, r)], 'S')
                    add([-z, e(r, b)], 'S')
            add([-s(q, n)] + wit, 'S')

    def rel(u, v):
        """literal of 'recorded orthogonality' between two anchor vertices, or None if impossible."""
        if u[0] != v[0]:
            return e(u, v)
        if not coinc:
            return None
        return s(u, v)

    # Bob groups
    g1 = {u: pool.id(('g1', u)) for u in V}
    g2 = {}
    for u, v in cross:
        g2[(u, v)] = pool.id(('g2', u, v))
        add([-g2[(u, v)], e(u, v)], 'G')
    g3 = {}
    for T in all_triples(P, general_t3 and coinc):
        rl = [rel(a, b) for a, b in itertools.combinations(T, 2)]
        if any(r is None for r in rl):
            continue
        g3[T] = pool.id(('g3',) + T)
        for r in rl:
            add([-g3[T], r], 'G')
    groups_at = {u: [g1[u]] + [g2[k] for k in g2 if u in k] + [g3[k] for k in g3 if u in k] for u in V}
    served = {u: pool.id(('srv', u)) for u in V}
    if coinc:
        gd = {u: pool.id(('gd', u)) for u in V}
        for u in V:
            add([-gd[u]] + groups_at[u], 'D')
        for u in V:
            zs = []
            for v in V:
                if v[0] == u[0]:
                    continue
                z = pool.id(('zz', v, u))
                zs.append(z)
                add([-z, c(u, v)], 'D')
                add([-z, gd[v]], 'D')
            add([-served[u], gd[u]] + zs, 'D')
    else:
        for u in V:
            add([-served[u]] + groups_at[u], 'D')
    allgroups = list(g1.values()) + list(g2.values()) + list(g3.values())
    ncard0 = len(clauses)
    if card:
        cd = CardEnc.atmost(lits=allgroups, bound=B, vpool=pool, encoding=EncType.seqcounter)
        for cl in cd.clauses:
            add(cl, 'CARD')

    # coverage of every Alice word
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        wset = set(word)
        lits = []
        for u in word:
            cv = pool.id(('cw', t, u))
            lits.append(cv)
            add([-cv, served[u]], 'W')
            add([-cv] + [e(u, w) for w in word if w != u], 'W')
        if tri_extra:
            for T, gv in g3.items():
                if wset & set(T):
                    continue
                d = pool.id(('dw', t, T))
                lits.append(d)
                add([-d, gv], 'W')
                for q in T:
                    cl = [-d] + [e(q, w) for w in word if w[0] != q[0]]
                    if coinc:
                        cl.append(s(q, word[q[0]]))
                    add(cl, 'W')
        if word_selectors:                      # testing only: requirement literal per word
            lits = lits + [-pool.id(('req', t))]
        add(lits, 'W')
    info = {'P': P, 'B': B, 'coinc': coinc, 'tri_extra': tri_extra, 'general_t3': general_t3,
            'tags': tags, 'g1': g1, 'g2': g2, 'g3': g3, 'cross': cross, 'allgroups': allgroups,
            'nvars_semantic': None}
    return clauses, pool, info


def lex_clauses(P, pool):
    """Lex-leader clauses on the edge variables (same generators/order/encoding as nonmax/symbreak.py)."""
    import sys, os
    here = os.path.dirname(os.path.abspath(__file__))
    nonmax = os.path.abspath(os.path.join(here, '..', '..', '..', 'nonmax'))
    if nonmax not in sys.path:
        sys.path.insert(0, nonmax)
    import symbreak

    def ev(u, v):
        return pool.id(('e',) + vk(u, v))

    return symbreak.clauses(P, ev, pool)


def decode(model, pool, info):
    P = info['P']
    ms = set(l for l in model if l > 0)
    E, C = [], []
    for u, v in info['cross']:
        if pool.id(('e', u, v)) in ms:
            E.append((u, v))
        if info['coinc'] and pool.id(('c', u, v)) in ms:
            C.append((u, v))
    groups = []
    for u, g in info['g1'].items():
        if g in ms:
            groups.append([u])
    for k, g in info['g2'].items():
        if g in ms:
            groups.append(list(k))
    for k, g in info['g3'].items():
        if g in ms:
            groups.append(list(k))
    return E, C, groups


# ---------------------------------------------------------------- semantics (independent of the CNF)
class Config:
    """Class-level semantics of a (partial) assignment: edges E and coincidences C (vertex pairs)."""

    def __init__(self, P, E, C):
        self.P = P
        self.V = verts(P)
        self.E = {frozenset(map(tuple, p)) for p in E}
        self.C = {frozenset(map(tuple, p)) for p in C}
        parent = {v: v for v in self.V}

        def find(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        for p in self.C:
            a, b = tuple(p)
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb
        self.cls = {v: find(v) for v in self.V}
        self.members = {}
        for v in self.V:
            self.members.setdefault(self.cls[v], set()).add(v)
        # recorded orthogonality between classes
        self.rec = set()
        for p in self.E:
            a, b = tuple(p)
            if a[0] != b[0]:
                self.rec.add(frozenset((self.cls[a], self.cls[b])))

    def recorded(self, u, v):
        return frozenset((self.cls[u], self.cls[v])) in self.rec

    def same_class(self, u, v):
        return self.cls[u] == self.cls[v]

    def group_valid(self, g):
        g = [tuple(x) for x in g]
        if len(g) == 1:
            return True
        if len(g) == 2:
            u, v = g
            return u[0] != v[0] and frozenset((u, v)) in self.E
        return all(self.recorded(a, b) and not self.same_class(a, b) for a, b in itertools.combinations(g, 2))

    def excluded(self, word, g):
        g = [tuple(x) for x in g]
        word = [tuple(w) for w in word]
        outs = []          # each outcome: predicate on a vertex n (credited zero)
        for a in g:
            outs.append(lambda n, a=a: self.recorded(a, n))
        if len(g) == 1:
            u = g[0]
            perp = lambda n, u=u: self.same_class(n, u)
            outs += [perp, perp]
        elif len(g) == 2:
            u, v = g
            outs.append(lambda n, u=u, v=v: self.same_class(n, u) or self.same_class(n, v))
        return all(any(f(n) for n in word) for f in outs)

    def covers(self, groups):
        if not all(self.group_valid(g) for g in groups):
            return False
        for t in itertools.product(range(3), repeat=self.P):
            word = [(x, t[x]) for x in range(self.P)]
            if not any(self.excluded(word, g) for g in groups):
                return False
        return True

    def uncovered(self, groups):
        out = []
        for t in itertools.product(range(3), repeat=self.P):
            word = [(x, t[x]) for x in range(self.P)]
            if not any(self.excluded(word, g) for g in groups):
                out.append(t)
        return out


def minimize(P, E, C, groups):
    """Greedy removal of edges, then coincidences, keeping coverage and group validity (class semantics)."""
    E = sorted({vk(*p) for p in E})
    C = sorted({vk(*p) for p in C})
    assert Config(P, E, C).covers(groups)
    for p in list(E):
        trial = [q for q in E if q != p]
        if Config(P, trial, C).covers(groups):
            E = trial
    for p in list(C):
        trial = [q for q in C if q != p]
        if Config(P, E, trial).covers(groups):
            C = trial
    return E, C


def relabel_pair(p, sig, pis):
    (x, i), (y, j) = p
    return vk((sig[x], pis[x][i]), (sig[y], pis[y][j]))


def images(core, P):
    """All relabelled images of a core (dict with lists 'E', 'C', 'N' of vertex pairs)."""
    parts = sorted({w[0] for key in ('E', 'C', 'N') for p in core[key] for w in p})
    out = set()
    for f in itertools.permutations(range(P), len(parts)):
        fm = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            pm = dict(zip(parts, perms))

            def mp(p):
                (x, i), (y, j) = p
                return vk((fm[x], pm[x][i]), (fm[y], pm[y][j]))

            out.add((frozenset(mp(p) for p in core['E']), frozenset(mp(p) for p in core['C']),
                     frozenset(mp(p) for p in core['N'])))
    return out


def block_clause(img, pool):
    E, C, N = img
    cl = [-pool.id(('e',) + p) for p in sorted(E)]
    cl += [-pool.id(('c',) + p) for p in sorted(C)]
    cl += [pool.id(('c',) + p) for p in sorted(N)]
    return cl
