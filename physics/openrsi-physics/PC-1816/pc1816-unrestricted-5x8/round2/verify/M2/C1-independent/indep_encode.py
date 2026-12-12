#!/usr/bin/env python3
"""Independent re-encoding (verifier of claim C1, track M2 round 2) of the coincident-ray
steered-basis model, written from the model DEFINITION only (no code from cmodel.py).

Geometry: P Alice settings, vertices (x,i); K > 0; X_{x,0..2} K-orthonormal steered vectors.
Variables on cross-setting pairs:  E(u,v) = [u^* v = 0],  C(u,v) = [u ~ v].
Valid necessary rules (proved in the verifier report):
  R2  : u is not orthogonal to all three vertices of another setting.
  R1' : 4-cycle a-b-c-d-a (consecutive pairs cross-setting)  =>  C(a,c) or C(b,d)   (same-setting diagonals dropped)
  R3' : hexagon x,y with permutation pi  =>  C(x_i, y_pi(i)) for every i
  Q1  : C(u,v) => not E(u,v)       Q2 : u coincides with at most one vertex of a setting
  Q3  : C transitive (three distinct settings)   Q4 : C(u,v) => (E(u,w) <=> E(v,w)), w in a third setting
  Q5  : C(x_i,y_j), C(x_i',y_j') => C(x_i'',y_j'')
Class semantics (LITERAL, as in the model definition):
  class(u) = {u} U {a : C(u,a)};  Rec(u,v) <= exists a in class(u), b in class(v), a,b in different
  settings, E(a,b)  (encoded one-directionally: Rec -> OR of witnesses; it is used only positively).
  Groups: T1(u) (always valid), T2(u,v) (cross pair, E(u,v)), T3(a,b,c) (any 3 vertices, pairwise Rec and
  pairwise different classes).  Outcome 'ray a' has a credited zero with n iff Rec(a,n); a T1(u) perp
  outcome iff n in class(u); the T2(u,v) perp outcome iff n in class(u) or class(v).
  A group excludes a word iff every outcome has a credited zero with some vertex of the word.
Cover: every one of the 3^P words is excluded by some selected group; at most B groups selected
(totalizer encoding -- the track used a sequential counter).
Cores: full relabelling orbits (injective setting maps x outcome permutations), computed here.
Symmetry breaking (optional): my own lex-leader encoding over my own variable order, for generators
of S_P x S_3^P (adjacent setting transpositions and adjacent outcome transpositions).
"""
import argparse
import gzip
import itertools
import json
import os
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def kp(u, v):
    return (u, v) if u < v else (v, u)


class Enc:
    def __init__(self, P, B, rules=True, q6=False, card_enc='totalizer'):
        self.P, self.B = P, B
        self.V = [(x, i) for x in range(P) for i in range(3)]
        self.pool = IDPool()
        self.cls = []
        self.fam = {}
        V = self.V
        self.cross = [kp(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
        for p in self.cross:
            self.E(*p)
        for p in self.cross:
            self.C(*p)
        self.ne = len(self.cross)
        if rules:
            self.add_rules(q6)
        self.add_rec()
        self.add_groups_and_cover(card_enc)

    # ---- variables
    def E(self, u, v):
        assert u[0] != v[0]
        return self.pool.id(('E',) + kp(u, v))

    def C(self, u, v):
        assert u[0] != v[0]
        return self.pool.id(('C',) + kp(u, v))

    def add(self, cl, fam):
        self.cls.append(list(cl))
        self.fam[fam] = self.fam.get(fam, 0) + 1

    def member(self, n, u):
        """literal/constant for [n in class(u)]: True, False or an int literal."""
        if n == u:
            return True
        if n[0] == u[0]:
            return False
        return self.C(n, u)

    def sameclass(self, a, b):
        if a == b:
            return True
        if a[0] == b[0]:
            return False
        return self.C(a, b)

    # ---- rules
    def add_rules(self, q6):
        V, P = self.V, self.P
        E, C = self.E, self.C
        # R2
        for u in V:
            for y in range(P):
                if y != u[0]:
                    self.add([-E(u, (y, j)) for j in range(3)], 'R2')
        # R1' : enumerate 4-cycles as sets of 4 edges
        seen = set()
        for a, b, c, d in itertools.permutations(V, 4):
            cyc = [(a, b), (b, c), (c, d), (d, a)]
            if any(p[0][0] == p[1][0] for p in cyc):
                continue
            key = frozenset(frozenset(p) for p in cyc)
            if key in seen:
                continue
            seen.add(key)
            cl = [-E(p, q) for p, q in cyc]
            if a[0] != c[0]:
                cl.append(C(a, c))
            if b[0] != d[0]:
                cl.append(C(b, d))
            self.add(cl, 'R1')
        # R3'
        for x in range(P):
            for y in range(P):
                if x >= y:
                    continue
                for pi in itertools.permutations(range(3)):
                    hexa = [-E((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]]
                    for i in range(3):
                        self.add(hexa + [C((x, i), (y, pi[i]))], 'R3')
        # Q1
        for u, v in self.cross:
            self.add([-C(u, v), -E(u, v)], 'Q1')
        # Q2
        for u in V:
            for y in range(P):
                if y == u[0]:
                    continue
                for j in range(3):
                    for k in range(j + 1, 3):
                        self.add([-C(u, (y, j)), -C(u, (y, k))], 'Q2')
        # Q3 (all ordered triples in 3 distinct settings)
        for u, v, w in itertools.permutations(V, 3):
            if len({u[0], v[0], w[0]}) == 3:
                self.add([-C(u, v), -C(v, w), C(u, w)], 'Q3')
        # Q4
        for u, v in self.cross:
            for w in V:
                if w[0] in (u[0], v[0]):
                    continue
                self.add([-C(u, v), -E(u, w), E(v, w)], 'Q4')
                self.add([-C(u, v), E(u, w), -E(v, w)], 'Q4')
        # Q5
        for x in range(P):
            for y in range(P):
                if x == y:
                    continue
                for i, i2 in itertools.permutations(range(3), 2):
                    for j, j2 in itertools.permutations(range(3), 2):
                        i3, j3 = 3 - i - i2, 3 - j - j2
                        self.add([-C((x, i), (y, j)), -C((x, i2), (y, j2)), C((x, i3), (y, j3))], 'Q5')
        if q6:
            for x in range(P):
                for y in range(P):
                    if x == y:
                        continue
                    for i, i2 in itertools.permutations(range(3), 2):
                        for j, j2 in itertools.permutations(range(3), 2):
                            u, w2, v, w = (x, i), (x, i2), (y, j), (y, j2)
                            self.add([-C(u, v), -C(w2, w), -E(u, w), E(v, w2)], 'Q6')
                            self.add([-C(u, v), -C(w2, w), E(u, w), -E(v, w2)], 'Q6')

    # ---- class-level recorded orthogonality
    def add_rec(self):
        V = self.V
        self.rec = {}
        for u, v in itertools.combinations_with_replacement(V, 2):
            r = self.pool.id(('Rec', u, v))
            self.rec[(u, v)] = r
            wits = []
            for a in V:
                ma = self.member(a, u)
                if ma is False:
                    continue
                for b in V:
                    if b[0] == a[0]:
                        continue
                    mb = self.member(b, v)
                    if mb is False:
                        continue
                    w = self.pool.id(('RW', u, v, a, b))
                    wits.append(w)
                    self.add([-w, self.E(a, b)], 'RW')
                    if ma is not True:
                        self.add([-w, ma], 'RW')
                    if mb is not True:
                        self.add([-w, mb], 'RW')
            self.add([-r] + wits, 'Rec')

    def Rec(self, a, b):
        return self.rec[(a, b)] if (a, b) in self.rec else self.rec[(b, a)]

    # ---- groups and cover
    def add_groups_and_cover(self, card_enc):
        V, P = self.V, self.P
        groups = []          # (name, sel var, outcomes); outcome = function n -> list of literals/consts
        for u in V:
            s = self.pool.id(('sel1', u))
            outs = [lambda n, u=u: [self.Rec(u, n)], lambda n, u=u: [self.member(n, u)]]
            groups.append((('T1', u), s, outs))
        for u, v in self.cross:
            s = self.pool.id(('sel2', u, v))
            self.add([-s, self.E(u, v)], 'G2')
            outs = [lambda n, u=u: [self.Rec(u, n)], lambda n, v=v: [self.Rec(v, n)],
                    lambda n, u=u, v=v: [self.member(n, u), self.member(n, v)]]
            groups.append((('T2', u, v), s, outs))
        for T in itertools.combinations(V, 3):
            s = self.pool.id(('sel3',) + T)
            for a, b in itertools.combinations(T, 2):
                self.add([-s, self.Rec(a, b)], 'G3')
                sc = self.sameclass(a, b)
                if sc is True:
                    self.add([-s], 'G3')
                elif sc is not False:
                    self.add([-s, -sc], 'G3')
            outs = [lambda n, a=a: [self.Rec(a, n)] for a in T]
            groups.append((('T3',) + T, s, outs))
        self.groups = groups
        self.sel = [g[1] for g in groups]
        for t in itertools.product(range(3), repeat=P):
            word = [(x, t[x]) for x in range(P)]
            xs = []
            for name, s, outs in groups:
                X = self.pool.id(('X', t, name))
                cls = [[-X, s]]
                dead = False
                for o in outs:
                    lits = []
                    sat = False
                    for n in word:
                        for z in o(n):
                            if z is True:
                                sat = True
                            elif z is False:
                                pass
                            else:
                                lits.append(z)
                    if sat:
                        continue
                    if not lits:
                        dead = True
                        break
                    cls.append([-X] + lits)
                if dead:
                    continue
                for cl in cls:
                    self.add(cl, 'X')
                xs.append(X)
            self.add(xs, 'WORD')
        enc = {'totalizer': EncType.totalizer, 'seqcounter': EncType.seqcounter,
               'sortnetwrk': EncType.sortnetwrk, 'kmtotalizer': EncType.kmtotalizer,
               'cardnetwrk': EncType.cardnetwrk}[card_enc]
        cd = CardEnc.atmost(lits=self.sel, bound=self.B, vpool=self.pool, encoding=enc)
        for cl in cd.clauses:
            self.add(cl, 'CARD')

    # ---- cores
    def core_images(self, core):
        """full orbit of a core {E,C,N} (lists of vertex pairs) under injective setting maps x S3^k."""
        P = self.P
        parts = sorted({w[0] for key in ('E', 'C', 'N') for p in core.get(key, []) for w in p})
        out = set()
        for f in itertools.permutations(range(P), len(parts)):
            fm = dict(zip(parts, f))
            for perms in itertools.product(list(itertools.permutations(range(3))), repeat=len(parts)):
                pm = dict(zip(parts, perms))

                def mp(p):
                    (x, i), (y, j) = p
                    return kp((fm[x], pm[x][i]), (fm[y], pm[y][j]))
                out.add(tuple(frozenset(mp(tuple(map(tuple, p))) for p in core.get(key, []))
                              for key in ('E', 'C', 'N')))
        return out

    def add_core(self, core):
        n = 0
        for Ei, Ci, Ni in self.core_images(core):
            cl = [-self.E(*p) for p in sorted(Ei)] + [-self.C(*p) for p in sorted(Ci)] + \
                 [self.C(*p) for p in sorted(Ni)]
            self.add(cl, 'CORE')
            n += 1
        return n

    # ---- my own lex-leader symmetry breaking
    def act(self, sig, pis, p):
        (x, i), (y, j) = p
        return kp((sig[x], pis[x][i]), (sig[y], pis[y][j]))

    def generators(self):
        P = self.P
        ident = list(range(P))
        idp = [tuple(range(3))] * P
        gens = []
        for x in range(P - 1):
            sig = ident[:]
            sig[x], sig[x + 1] = sig[x + 1], sig[x]
            gens.append((tuple(sig), idp))
        for x in range(P):
            for a in range(2):
                pis = list(idp)
                pi = [0, 1, 2]
                pi[a], pi[a + 1] = pi[a + 1], pi[a]
                pis[x] = tuple(pi)
                gens.append((tuple(ident), pis))
        return gens

    def add_lex(self, order='E', extra_setting_perms=False):
        """x <=_lex x o g for each generator g, on the ordered E variables (my order: (x,y,i,j))."""
        P = self.P
        pairs = sorted(self.cross, key=lambda p: (p[0][0], p[1][0], p[0][1], p[1][1]))
        gens = self.generators()
        if extra_setting_perms:
            idp = [tuple(range(3))] * P
            for sig in itertools.permutations(range(P)):
                if list(sig) != list(range(P)):
                    gens.append((tuple(sig), idp))
        nl = 0
        for sig, pis in gens:
            xs = [self.E(*p) for p in pairs]
            ys = [self.E(*self.act(sig, pis, p)) for p in pairs]
            eq = None             # None == constant true (prefix equal so far)
            for xi, yi in zip(xs, ys):
                if xi == yi:
                    continue
                # eq -> (xi <= yi)
                self.add(([-eq] if eq else []) + [-xi, yi], 'LEX')
                nxt = self.pool.id(('lexeq', sig, tuple(pis), xi))
                # eq & xi==yi -> nxt
                self.add(([-eq] if eq else []) + [xi, yi, nxt], 'LEX')
                self.add(([-eq] if eq else []) + [-xi, -yi, nxt], 'LEX')
                eq = nxt
                nl += 1
        return nl


def write_cnf(path, clauses, nv):
    with gzip.open(path, 'wt') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


def load_b2_cores(root):
    st = json.load(open(os.path.join(root, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
    return [{'E': c, 'C': [], 'N': []} for c in st['cores']]


def load_fresh_cores(root):
    st = json.load(open(os.path.join(root, 'round2', 'steered', 'coincident', 'runs', 'P4B11_fresh.json')))
    return [{'E': c['E'], 'C': c['C'], 'N': c['N']} for c in st['cores']]


ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'

if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--cores', default='b2', choices=['b2', 'fresh', 'none'])
    ap.add_argument('--lex', action='store_true')
    ap.add_argument('--lexall', action='store_true')
    ap.add_argument('--q6', action='store_true')
    ap.add_argument('--card', default='totalizer')
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--name', required=True)
    ap.add_argument('--proof', action='store_true')
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--outdir', default=None)
    a = ap.parse_args()
    out = a.outdir or os.path.dirname(os.path.abspath(__file__))
    t0 = time.time()
    en = Enc(a.P, a.B, q6=a.q6, card_enc=a.card)
    nimg = 0
    cores = []
    if a.cores == 'b2':
        cores = load_b2_cores(ROOT)
    elif a.cores == 'fresh':
        cores = load_fresh_cores(ROOT)
    for c in cores:
        nimg += en.add_core(c)
    nlex = en.add_lex(extra_setting_perms=a.lexall) if (a.lex or a.lexall) else 0
    nv = en.pool.top
    rec = {'name': a.name, 'P': a.P, 'B': a.B, 'cores': a.cores, 'n_cores': len(cores), 'core_images': nimg,
           'lex': bool(a.lex or a.lexall), 'lexall': a.lexall, 'q6': a.q6, 'card': a.card, 'vars': nv,
           'clauses': len(en.cls), 'families': en.fam, 'build_s': round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)
    if a.write:
        write_cnf(os.path.join(out, a.name + '.cnf.gz'), en.cls, nv)
    from pysat.solvers import Solver
    t1 = time.time()
    s = Solver(name=a.solver, bootstrap_with=en.cls, with_proof=a.proof)
    ok = s.solve()
    rec['solver'] = a.solver
    rec['result'] = 'SAT' if ok else 'UNSAT'
    rec['solve_s'] = round(time.time() - t1, 1)
    if ok:
        m = set(l for l in s.get_model() if l > 0)
        rec['model_E'] = [p for p in en.cross if en.E(*p) in m]
        rec['model_C'] = [p for p in en.cross if en.C(*p) in m]
        rec['model_groups'] = [g[0] for g in en.groups if g[1] in m]
    if a.proof and not ok:
        pr = s.get_proof()
        with gzip.open(os.path.join(out, a.name + '.drat.gz'), 'wt') as f:
            for line in pr:
                f.write(line.strip() + '\n')
        rec['proof_lines'] = len(pr)
    s.delete()
    print(json.dumps({k: v for k, v in rec.items() if k not in ('families',)}, default=str), flush=True)
    json.dump(rec, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), a.name + '.json'), 'w'), indent=1, default=str)
