#!/usr/bin/env python3
"""Independent re-encoding of the archived 4x11 steered-basis model (claim C3 check).

Written from the model description (nonmax/README.md sections 2-3, graph_sat.py docstring),
without calling graph_sat.build, symbreak or cegar.images:
  * edge variables for cross-setting pairs of Alice outcomes (G-adjacency);
  * rule 1: no 4-cycle with all consecutive pairs cross-setting;
  * rule 2: no vertex adjacent to all three outcomes of another setting;
  * rule 3: no hexagon (all six off-permutation pairs of two settings adjacent);
  * Bob groups T1(u) (any u), T2(u,v) (needs edge uv), T3(u,v,w) (needs a triangle);
    at most B groups (totalizer encoding instead of the archived sequential counter);
  * every Alice word W (one outcome per setting) excluded:  some u in W lies in a chosen
    group and has a neighbour in W, or some chosen triangle T has every vertex with a
    neighbour in W (here for ALL triangles, not only those disjoint from W);
  * lex-leader constraints e <=_lex sigma(e) for the same generators/order, own encoding;
  * blocking: for each core, all images under the full group S_4 x S_3^4 (own enumeration).
Modes:
  --sanity : no cores; find solutions, check them with an independent coverage checker, and
             cross-check them against graph_sat.build's formula (and vice versa) via assumptions.
  default  : solve with cores (+ lex unless --no-lex) and report SAT/UNSAT.
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

sys.dont_write_bytecode = True
from pysat.card import CardEnc, EncType  # noqa: E402
from pysat.formula import IDPool  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


class Model:
    def __init__(self, P, B, lex=True, card='totalizer', reverse=False):
        self.P, self.B = P, B
        self.reverse = reverse
        V = [(x, i) for x in range(P) for i in range(3)]
        self.V = V
        self.pool = IDPool(start_from=1)
        self.cl = []
        self.cross = [(u, v) for u in V for v in V if u < v and u[0] != v[0]]
        self.E = {(u, v): self.pool.id(('E', u, v)) for (u, v) in self.cross}
        # rule 1
        c4 = set()
        for p, q, r, s in itertools.permutations(V, 4):
            cyc = [(p, q), (q, r), (r, s), (s, p)]
            if all(a[0] != b[0] for a, b in cyc):
                c4.add(frozenset(self.e(a, b) for a, b in cyc))
        for c in c4:
            self.cl.append([-l for l in sorted(c)])
        self.n_c4 = len(c4)
        # rule 2
        for u in V:
            for x in range(P):
                if x != u[0]:
                    self.cl.append([-self.e(u, (x, i)) for i in range(3)])
        # rule 3
        for x in range(P):
            for y in range(x + 1, P):
                for pi in itertools.permutations(range(3)):
                    self.cl.append([-self.e((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]])
        # groups
        self.G1 = {u: self.pool.id(('G1', u)) for u in V}
        self.G2 = {}
        for (u, v) in self.cross:
            g = self.pool.id(('G2', u, v))
            self.G2[(u, v)] = g
            self.cl.append([-g, self.e(u, v)])
        self.G3 = {}
        for T in itertools.combinations(V, 3):
            if len({q[0] for q in T}) == 3:
                g = self.pool.id(('G3', T))
                self.G3[T] = g
                for a, b in itertools.combinations(T, 2):
                    self.cl.append([-g, self.e(a, b)])
        self.groups_of = {u: [self.G1[u]] + [g for k, g in self.G2.items() if u in k]
                          + [g for k, g in self.G3.items() if u in k] for u in V}
        allg = list(self.G1.values()) + list(self.G2.values()) + list(self.G3.values())
        self.allg = allg
        enc = {'totalizer': EncType.totalizer, 'seqcounter': EncType.seqcounter,
               'sortnetwrk': EncType.sortnetwrk, 'cardnetwrk': EncType.cardnetwrk}[card]
        cc = CardEnc.atmost(lits=allg, bound=B, top_id=self.pool.top, encoding=enc)
        self.pool.occupy(self.pool.top + 1, max(abs(l) for c in cc.clauses for l in c) + 1)
        self.cl.extend(cc.clauses)
        top = max([self.pool.top] + [abs(l) for c in cc.clauses for l in c])
        self.top = top
        # coverage
        self.nwords = 0
        for t in itertools.product(range(3), repeat=P):
            W = [(x, t[x]) for x in range(P)]
            lits = []
            for u in W:
                a = self.new()
                lits.append(a)
                self.cl.append([-a] + self.groups_of[u])
                self.cl.append([-a] + [self.e(u, w) for w in W if w[0] != u[0]])
            for T, g in self.G3.items():
                d = self.new()
                lits.append(d)
                self.cl.append([-d, g])
                for q in T:
                    self.cl.append([-d] + [self.e(q, w) for w in W if w[0] != q[0]])
            self.cl.append(lits)
            self.nwords += 1
        if lex:
            self.add_lex()

    def new(self):
        self.top += 1
        return self.top

    def e(self, u, v):
        return self.E[(u, v) if u < v else (v, u)]

    def add_lex(self):
        P, V = self.P, self.V
        order = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
        if self.reverse:
            order = order[::-1]          # a different (still valid) lex order
        gens = []
        for x in range(P):
            for i in range(2):
                gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
        for x in range(P - 1):
            gens.append({**{(x, i): (x + 1, i) for i in range(3)}, **{(x + 1, i): (x, i) for i in range(3)}})
        self.n_lex = 0
        for m in gens:
            s = lambda w: m.get(w, w)
            xs = [self.e(u, v) for u, v in order]
            ys = [self.e(s(u), s(v)) for u, v in order]
            # eq[k] true => xs[:k] == ys[:k]; eq[0] = true
            eq_prev = None
            for k, (x, y) in enumerate(zip(xs, ys)):
                if x == y:
                    continue
                pre = [] if eq_prev is None else [-eq_prev]
                self.cl.append(pre + [-x, y])           # prefix equal -> x <= y
                eq = self.new()
                self.cl.append(pre + [x, y, eq])        # prefix equal, x = y = 0 -> eq
                self.cl.append(pre + [-x, -y, eq])      # prefix equal, x = y = 1 -> eq
                eq_prev = eq
                self.n_lex += 3

    def block_cores(self, cores):
        n = 0
        P = self.P
        perms3 = list(itertools.permutations(range(3)))
        seen_total = 0
        for C in cores:
            C = [(tuple(a), tuple(b)) for a, b in C]
            imgs = set()
            for f in itertools.permutations(range(P)):
                for pis in itertools.product(perms3, repeat=P):
                    def s(w):
                        return (f[w[0]], pis[w[0]][w[1]])
                    img = frozenset(tuple(sorted((s(a), s(b)))) for a, b in C)
                    imgs.add(img)
            for img in imgs:
                self.cl.append([-self.e(a, b) for a, b in sorted(img)])
            n += len(imgs)
            seen_total += 1
        return n


def covered(edges, groups, P):
    """Independent coverage checker (model semantics)."""
    adj = {}
    for u, v in edges:
        adj.setdefault(tuple(u), set()).add(tuple(v))
        adj.setdefault(tuple(v), set()).add(tuple(u))
    served = {tuple(q) for g in groups for q in g}
    tri = [tuple(map(tuple, g)) for g in groups if len(g) == 3]
    bad = []
    for t in itertools.product(range(3), repeat=P):
        W = {(x, t[x]) for x in range(P)}
        ok = any(u in served and adj.get(u, set()) & W for u in W)
        ok = ok or any(all(adj.get(q, set()) & W for q in T) for T in tri)
        if not ok:
            bad.append(t)
    return bad


def decode(M, model):
    ms = {l for l in model if l > 0}
    edges = [(u, v) for (u, v), x in M.E.items() if x in ms]
    groups = [[u] for u, g in M.G1.items() if g in ms] + [list(k) for k, g in M.G2.items() if g in ms] \
        + [list(k) for k, g in M.G3.items() if g in ms]
    return edges, groups


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--cores', default=os.path.join(ROOT, 'attack/verify/A2/C3-logic/initial_copy_untouched.json'))
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--card', default='totalizer')
    ap.add_argument('--no-lex', action='store_true')
    ap.add_argument('--reverse', action='store_true', help='lex-leader on the reversed edge order')
    ap.add_argument('--sanity', type=int, default=0, help='number of sampled solutions for the no-core cross-check')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    t0 = time.time()
    M = Model(a.P, a.B, lex=not a.no_lex, card=a.card, reverse=a.reverse)
    rep = {'P': a.P, 'B': a.B, 'lex': not a.no_lex, 'reverse': a.reverse, 'card': a.card, 'n_edge_vars': len(M.E), 'n_c4': M.n_c4,
           'n_groups': len(M.allg), 'n_words': M.nwords, 'n_lex_clauses': getattr(M, 'n_lex', 0)}
    if a.sanity:
        sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
        import graph_sat as GS
        import symbreak
        cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)
        gs = Solver(name='cadical195', bootstrap_with=cnf.clauses)

        def gev(u, v):
            u, v = (u, v) if u < v else (v, u)
            return ids.id(('e', u, v))
        if not a.no_lex:
            for c in symbreak.clauses(a.P, gev, ids):
                gs.add_clause(c)
        ms = Solver(name='cadical195', bootstrap_with=M.cl)
        rng = random.Random(1)
        out = []
        for k in range(a.sanity):
            # random partial assumption on edges to diversify solutions
            assum_e = []
            for (u, v), x in M.E.items():
                r = rng.random()
                if r < 0.08:
                    assum_e.append((u, v, True))
                elif r < 0.30:
                    assum_e.append((u, v, False))
            # (A) my model -> GS model
            A = [M.e(u, v) if b else -M.e(u, v) for u, v, b in assum_e]
            okA = ms.solve(assumptions=A)
            recA = {'k': k, 'mine_sat': okA}
            if okA:
                edges, groups = decode(M, ms.get_model())
                recA['mine_cov_bad'] = len(covered(edges, groups, a.P))
                eset = {(u, v) for u, v in edges}
                ass = [gev(u, v) if (u, v) in eset else -gev(u, v) for (u, v) in cross]
                gids = []
                for g in groups:
                    if len(g) == 1:
                        gids.append(ids.id(('g1', g[0])))
                    elif len(g) == 2:
                        gids.append(ids.id(('g2', g[0], g[1])))
                    else:
                        gids.append(ids.id(('g3',) + tuple(g)))
                allgs = [i for o, i in ids.obj2id.items() if o[0] in ('g1', 'g2', 'g3')]
                ass += [i if i in gids else -i for i in allgs]
                recA['gs_accepts_mine'] = gs.solve(assumptions=ass)
                recA['n_edges'], recA['n_groups'] = len(edges), len(groups)
            # (B) GS model -> my model
            Bas = [gev(u, v) if b else -gev(u, v) for u, v, b in assum_e]
            okB = gs.solve(assumptions=Bas)
            recA['gs_sat'] = okB
            if okB:
                edges, groups = GS.decode(gs.get_model(), ids, V, cross)
                recA['gs_cov_bad'] = len(covered(edges, groups, a.P))
                eset = {(tuple(u), tuple(v)) for u, v in edges}
                ass = [M.e(u, v) if (u, v) in eset else -M.e(u, v) for (u, v) in M.E]
                gl = {tuple(map(tuple, g)) for g in groups}
                ass += [g if (u,) in gl else -g for u, g in M.G1.items()]
                ass += [g if k2 in gl else -g for k2, g in M.G2.items()]
                ass += [g if k2 in gl else -g for k2, g in M.G3.items()]
                recA['mine_accepts_gs'] = ms.solve(assumptions=ass)
            out.append(recA)
        rep['sanity'] = out
        rep['sanity_summary'] = {
            'n': len(out),
            'mine_sat': sum(1 for r in out if r['mine_sat']),
            'gs_sat': sum(1 for r in out if r['gs_sat']),
            'mine_cov_bad_any': any(r.get('mine_cov_bad', 0) for r in out),
            'gs_cov_bad_any': any(r.get('gs_cov_bad', 0) for r in out),
            'gs_rejects_mine': sum(1 for r in out if r['mine_sat'] and not r['gs_accepts_mine']),
            'mine_rejects_gs': sum(1 for r in out if r['gs_sat'] and not r['mine_accepts_gs']),
            'sat_mismatch': sum(1 for r in out if r['mine_sat'] != r['gs_sat']),
        }
        print(json.dumps(rep['sanity_summary']), flush=True)
    else:
        cores = json.load(open(a.cores))['cores']
        nb = M.block_cores(cores)
        rep['n_block'] = nb
        rep['n_clauses'] = len(M.cl)
        rep['build_s'] = time.time() - t0
        print(json.dumps(rep), flush=True)
        t1 = time.time()
        with Solver(name=a.solver, bootstrap_with=M.cl) as s:
            r = s.solve()
            rep['solver'] = a.solver
            rep['result'] = 'SAT' if r else 'UNSAT'
            rep['solve_s'] = time.time() - t1
            if r:
                edges, groups = decode(M, s.get_model())
                rep['model_edges'], rep['model_groups'] = edges, groups
                rep['model_cov_bad'] = len(covered(edges, groups, a.P))
        print(json.dumps({k: rep[k] for k in ('solver', 'result', 'solve_s')}), flush=True)
    json.dump(rep, open(a.out, 'w'), default=list, indent=1)


if __name__ == '__main__':
    main()
