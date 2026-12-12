#!/usr/bin/env python3
"""Verifier's own metric-power closure (claim M1/C2), standard library only.

Model (steered-basis model of nonmax/README.md): K is a Hermitian positive-definite 3x3 matrix;
every Alice setting x is a K-orthonormal basis (x,0),(x,1),(x,2); an edge (u,v) between different
settings means u^* v = 0.  Optional assumption: rays of different settings are pairwise distinct.

Representation (different from B1's fact list and from M1's CNF): weighted union-find.  Each vertex v
carries an integer potential with v ~ K^pot(v) r, r the representative of its class ('~' means
proportional with a nonzero factor).  A class can be flagged 'eigen' (r is an eigenvector of K, so
all K-powers of r are proportional to r).  Every orthogonality fact u^*K^m v = 0 that the rule
systems can ever derive is a re-expression of a base fact (edges, m = 0; K-orthonormality, m = 1)
through the classes, so the closure stores only base facts and re-expresses them: class relation
(A, B, n) means r_A^* K^n r_B = 0 with n = pot(u) + pot(v) + m ('*' if A or B is eigen).
There is NO power limit: exponents are unbounded integers.

Rules (each valid for every PD K):
  positivity   relation (A, A, n)  ->  contradiction  (r^* K^n r > 0)
  distinct     two vertices of different settings in one class with equal potential, or in an
               eigen class  ->  proportional rays  ->  contradiction (only under the assumption)
  perp         for classes B, C and shift J: every (A, m) with (A,B,m) and (A,C,m+J) has K^m r_A in
               the perpendicular of {r_B, K^J r_C}; if r_B, K^J r_C are independent that is a line,
               so any two members are proportional: merge classes (or flag eigen if the same class
               appears with two different m).
  independence of r_B, K^J r_C (B != C):
     (a) some relation between B and C (r_B ~ K^J r_C would give r_C^* K^(J+n) r_C = 0);
     (c) distinct rays and b in B, c in C from different settings with J = pot(c) - pot(b)
         (any J if B or C is eigen);
     (e) B == C, J != 0, class known non-eigen (distinct rays and two vertices of different
         settings at different potentials);
     (d) [extended mode only] B eigen and C known non-eigen, or vice versa.
These subsume B1's rules (transfer, chain, eigen, common perpendicular with independence witness
'relation' or 'distinct rays at j = 0', positivity, self-orthogonality, distinct rays) and M1's CNF
schemas (set, pos, trans, chain, chaineig, eigR, eigP, pole, ind, hdef, perp, dr), at every power.
"""
import itertools


class ClassClosure:
    def __init__(self, P, edges, distinct, extended=False):
        self.P = P
        self.V = [(x, i) for x in range(P) for i in range(3)]
        self.distinct = distinct
        self.extended = extended
        self.parent = {v: v for v in self.V}
        self.pot = {v: 0 for v in self.V}
        self.eig = {v: False for v in self.V}
        self.base = []
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2):
                self.base.append(((x, i), (x, j), 1))
        for u, v in edges:
            u, v = tuple(u), tuple(v)
            assert u[0] != v[0], (u, v)
            self.base.append((u, v, 0))
        self.contra = None
        self.n_merges = 0
        self.n_eigen = 0

    # ------------------------------------------------------------ union-find with potentials
    def find(self, v):
        if self.parent[v] == v:
            return v, 0
        r, p = self.find(self.parent[v])
        self.pot[v] += p
        self.parent[v] = r
        return r, self.pot[v]

    def members(self):
        out = {}
        for v in self.V:
            r, p = self.find(v)
            out.setdefault(r, []).append((v, p))
        return out

    def known_noneigen(self, C, members):
        if not self.distinct or self.eig[C]:
            return False
        lst = members[C]
        for (u, pu), (w, pw) in itertools.combinations(lst, 2):
            if u[0] != w[0] and pu != pw:
                return True
        return False

    # ------------------------------------------------------------ relations and checks
    def class_rel(self):
        rel = {}
        for (u, v, m) in self.base:
            A, pu = self.find(u)
            B, pv = self.find(v)
            n = '*' if (self.eig[A] or self.eig[B]) else pu + pv + m
            rel.setdefault((A, B), set()).add(n)
            rel.setdefault((B, A), set()).add(n)
        return rel

    def check(self, rel, members):
        for A in members:
            if rel.get((A, A)):
                return {'rule': 'positivity', 'class': [list(v) for v, _ in members[A]]}
        if self.distinct:
            for r, lst in members.items():
                for (u, pu), (w, pw) in itertools.combinations(lst, 2):
                    if u[0] != w[0] and (self.eig[r] or pu == pw):
                        return {'rule': 'distinct_rays', 'pair': [list(u), list(w)]}
        return None

    def indep(self, B, C, J, rel, members):
        if B == C:
            return J != 0 and self.known_noneigen(B, members)
        if rel.get((B, C)):
            return True
        if self.distinct:
            for (b, pb) in members[B]:
                for (c, pc) in members[C]:
                    if b[0] != c[0] and (self.eig[B] or self.eig[C] or J == pc - pb):
                        return True
        if self.extended:
            if (self.eig[B] and self.known_noneigen(C, members)) or \
               (self.eig[C] and self.known_noneigen(B, members)):
                return True
        return False

    # ------------------------------------------------------------ perpendicular rule
    def perp_actions(self, rel, members):
        roots = list(members)
        actions = []
        for B in roots:
            for C in roots:
                if B == C and (self.eig[B] or not self.known_noneigen(B, members)):
                    continue
                eB, eC = self.eig[B], self.eig[C]
                per_J = {}
                universal = []
                for A in roots:
                    if A == B or A == C:
                        continue
                    SB, SC = rel.get((A, B)), rel.get((A, C))
                    if not SB or not SC:
                        continue
                    if self.eig[A]:
                        universal.append(A)
                        continue
                    if not eB and not eC:
                        for m in SB:
                            for n in SC:
                                per_J.setdefault(n - m, []).append((A, m))
                    elif eB and not eC:
                        # r_B eigen: perp of {r_B, K^J r_C}; members (A, n - J); J-independent -> J = 0
                        for n in SC:
                            per_J.setdefault(0, []).append((A, n))
                    elif eC and not eB:
                        for m in SB:
                            per_J.setdefault(0, []).append((A, m))
                    else:
                        # all K-powers of r_A lie in the perpendicular line -> eigen
                        per_J.setdefault(0, []).extend([(A, 0), (A, 1)])
                if universal:
                    keys = set(per_J)
                    keys.add(0)
                    if self.distinct and not (eB or eC):
                        for (b, pb) in members[B]:
                            for (c, pc) in members[C]:
                                if b[0] != c[0]:
                                    keys.add(pc - pb)
                    for J in keys:
                        per_J.setdefault(J, []).extend((A, 0) for A in universal)
                for J, lst in per_J.items():
                    if B == C and J == 0:
                        continue
                    if len(lst) < 2:
                        continue
                    if not self.indep(B, C, J, rel, members):
                        continue
                    first = lst[0]
                    for other in lst[1:]:
                        if other != first:
                            actions.append((first, other))
        return actions

    def apply(self, act):
        (A, m), (D, p) = act        # K^m r_A ~ K^p r_D  (A, D were roots when derived)
        A2, pa = self.find(A)
        D2, pd = self.find(D)
        m2, p2 = m + pa, p + pd     # K^m2 r_A2 ~ K^p2 r_D2
        if A2 == D2:
            if m2 != p2 and not self.eig[A2]:
                self.eig[A2] = True
                self.n_eigen += 1
                return True
            return False
        # r_A2 ~ K^(p2 - m2) r_D2
        self.parent[A2] = D2
        self.pot[A2] = p2 - m2
        self.eig[D2] = self.eig[D2] or self.eig[A2]
        self.n_merges += 1
        return True

    def run(self, max_iter=10000):
        for _ in range(max_iter):
            members = self.members()
            rel = self.class_rel()
            c = self.check(rel, members)
            if c:
                self.contra = c
                return c
            changed = False
            for act in self.perp_actions(rel, members):
                if self.apply(act):
                    changed = True
            if not changed:
                return None
        raise RuntimeError('no fixpoint')

    # ------------------------------------------------------------ reporting
    def derived_cross_orthogonal(self):
        rel = self.class_rel()
        out = []
        for u, v in itertools.combinations(self.V, 2):
            if u[0] == v[0]:
                continue
            A, pu = self.find(u)
            B, pv = self.find(v)
            S = rel.get((A, B), set())
            if '*' in S or (pu + pv) in S:
                out.append((u, v))
        return out

    def proportional_pairs(self):
        mem = self.members()
        out = []
        for r, lst in mem.items():
            for (u, pu), (w, pw) in itertools.combinations(lst, 2):
                out.append((u, w, 'any' if self.eig[r] else pu - pw))   # u ~ K^(pu-pw) w
        return out

    def summary(self):
        mem = self.members()
        return {'classes': len(mem), 'merges': self.n_merges, 'eigen_flags': self.n_eigen,
                'nontrivial_classes': [[[list(v), p] for v, p in lst] for r, lst in mem.items() if len(lst) > 1],
                'eigen_classes': [[list(v) for v, _ in lst] for r, lst in mem.items() if self.eig[r]]}


def closure_verdict(P, edges, distinct, extended=False):
    cl = ClassClosure(P, edges, distinct, extended)
    c = cl.run()
    return c, cl
