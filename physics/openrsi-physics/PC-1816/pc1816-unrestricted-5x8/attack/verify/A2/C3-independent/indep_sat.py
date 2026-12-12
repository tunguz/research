#!/usr/bin/env python3
"""Independent re-encoding (written from the model description, no archived code imported)
of the steered-basis G-adjacency SAT model of nonmax/ for P Alice settings and <= B Bob groups.

Model (nonmax/README.md sections 2-3):
  vertices (x,i): Alice setting x, outcome i; edge variables for cross-setting pairs only.
  rule 1  C4-free (every 4-cycle whose consecutive pairs are cross-setting is forbidden)
  rule 2  no vertex has 3 neighbours in one other setting
  rule 3  no hexagon between two settings (complement of a perfect matching)
  Bob groups: T1(u) any vertex; T2(u,v) needs edge uv; T3(u,v,w) triangle on 3 settings.
  Word W (one vertex per setting) is excluded by a group iff
     T1(u): u in W and u has a neighbour in W
     T2(u,v): T1(u) or T1(v)
     T3(T): every q in T has a neighbour in W (equivalently, for T meeting W in u: u has a nbr in W)
  every one of the 3^P words must be excluded; at most B groups.
  learned cores: every relabelling (S_3 wr S_P) image of each core edge set is forbidden.

Encoding choices deliberately differ from nonmax/graph_sat.py: own variable manager, hand-written
Sinz sequential counter, 'served' only in the needed direction, T3 extras for every triangle
(not only those disjoint from the word), own orbit enumeration, own lex-leader encoding.

Symmetry breaking modes:
  none      : no symmetry breaking (strongest statement, may be slow)
  archived  : lex-leader on edge variables, archived variable order and archived generators
              (adjacent outcome transpositions in each setting, adjacent setting transpositions)
  alt       : lex-leader with REVERSED variable order and ALL transpositions (3 per setting
              of outcomes, all C(P,2) of settings) -- a different but also sound scheme
"""
import argparse
import itertools
import json
import os
import sys
import time


class Vars:
    def __init__(self):
        self.n = 0
        self.names = {}

    def new(self, name=None):
        self.n += 1
        if name is not None:
            assert name not in self.names, name
            self.names[name] = self.n
        return self.n


def seq_counter_atmost(lits, k, vm):
    """Sinz sequential counter: sum(lits) <= k."""
    n = len(lits)
    cls = []
    if k >= n:
        return cls
    if k == 0:
        return [[-l] for l in lits]
    s = [[vm.new() for _ in range(k)] for _ in range(n - 1)]
    # i = 0
    cls.append([-lits[0], s[0][0]])
    for j in range(1, k):
        cls.append([-s[0][j]])
    for i in range(1, n - 1):
        cls.append([-lits[i], s[i][0]])
        cls.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            cls.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            cls.append([-s[i - 1][j], s[i][j]])
        cls.append([-lits[i], -s[i - 1][k - 1]])
    cls.append([-lits[n - 1], -s[n - 2][k - 1]])
    return cls


def group_elements(P):
    """All (setting perm, outcome perms) of S_3 wr S_P as vertex maps."""
    out = []
    for pi in itertools.permutations(range(P)):
        for sig in itertools.product(itertools.permutations(range(3)), repeat=P):
            out.append({(x, i): (pi[x], sig[x][i]) for x in range(P) for i in range(3)})
    return out


def cedge(u, v):
    return (u, v) if u < v else (v, u)


def orbit(core_edges, G):
    core_edges = [cedge(tuple(u), tuple(v)) for u, v in core_edges]
    seen = set()
    for g in G:
        seen.add(frozenset(cedge(g[u], g[v]) for u, v in core_edges))
    return seen


def build(P, B, cores, sym='archived', verbose=True):
    vm = Vars()
    V = [(x, i) for x in range(P) for i in range(3)]
    pairs = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]  # archived order
    E = {}
    for u, v in pairs:
        E[(u, v)] = vm.new(('e', u, v))

    def e(u, v):
        return E[cedge(u, v)]

    cls = []
    cnt = {}
    # rule 1: C4-free.  4-cycle a-b-c-d-a <-> {b,d} are two common cross neighbours of {a,c}
    c4 = set()
    for a, c in itertools.combinations(V, 2):
        nbrs = [w for w in V if w not in (a, c) and w[0] != a[0] and w[0] != c[0]]
        for b, d in itertools.combinations(nbrs, 2):
            cyc = frozenset([cedge(a, b), cedge(b, c), cedge(c, d), cedge(d, a)])
            c4.add(cyc)
    for cyc in c4:
        cls.append([-E[x] for x in sorted(cyc)])
    cnt['rule1_C4'] = len(c4)
    # rule 2
    n0 = len(cls)
    for u in V:
        for x in range(P):
            if x != u[0]:
                cls.append([-e(u, (x, i)) for i in range(3)])
    cnt['rule2'] = len(cls) - n0
    # rule 3
    n0 = len(cls)
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            cls.append([-e((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]])
    cnt['rule3'] = len(cls) - n0
    # groups
    g1 = {u: vm.new(('g1', u)) for u in V}
    g2 = {}
    for (u, v) in pairs:
        g2[(u, v)] = vm.new(('g2', u, v))
        cls.append([-g2[(u, v)], e(u, v)])
    g3 = {}
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3:
            g3[T] = vm.new(('g3', T))
            for u, v in itertools.combinations(T, 2):
                cls.append([-g3[T], e(u, v)])
    allg = list(g1.values()) + list(g2.values()) + list(g3.values())
    cnt['groups'] = len(allg)
    served = {}
    for u in V:
        served[u] = vm.new(('srv', u))
        cont = [g1[u]] + [g2[k] for k in g2 if u in k] + [g3[k] for k in g3 if u in k]
        cls.append([-served[u]] + cont)   # only the needed direction
    n0 = len(cls)
    cls += seq_counter_atmost(allg, B, vm)
    cnt['card'] = len(cls) - n0
    # coverage
    n0 = len(cls)
    for t in itertools.product(range(3), repeat=P):
        W = [(x, t[x]) for x in range(P)]
        lits = []
        for u in W:
            cv = vm.new()
            lits.append(cv)
            cls.append([-cv, served[u]])
            cls.append([-cv] + [e(u, w) for w in W if w != u])
        for T, gv in g3.items():
            dv = vm.new()
            lits.append(dv)
            cls.append([-dv, gv])
            for q in T:
                cls.append([-dv] + [e(q, w) for w in W if w[0] != q[0]])
        cls.append(lits)
    cnt['coverage'] = len(cls) - n0
    # cores
    n0 = len(cls)
    G = group_elements(P)
    orbit_sizes = []
    for C in cores:
        ob = orbit(C, G)
        orbit_sizes.append(len(ob))
        for img in ob:
            cls.append([-E[x] for x in sorted(img)])
    cnt['core_blocking'] = len(cls) - n0
    # symmetry breaking
    n0 = len(cls)
    if sym != 'none':
        if sym == 'archived':
            order = list(pairs)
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
        elif sym == 'alt':
            order = list(reversed(pairs))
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
        else:
            raise ValueError(sym)
        xs = [E[p] for p in order]
        for m in gens:
            s = lambda w: m.get(w, w)
            ys = [e(s(u), s(v)) for (u, v) in order]
            cls += lex_leq_full(xs, ys, vm)
    cnt['symbreak'] = len(cls) - n0
    if verbose:
        print(f'P={P} B={B} sym={sym} vars={vm.n} clauses={len(cls)} counts={cnt}', flush=True)
        print(f'orbit sizes: {orbit_sizes} total={sum(orbit_sizes)}', flush=True)
    info = {'vars': vm.n, 'clauses': len(cls), 'counts': cnt, 'orbit_sizes': orbit_sizes}
    return cls, vm, E, g1, g2, g3, info


def lex_leq_full(xs, ys, vm):
    """xs <=_lex ys with full definitional prefix-equality variables q_k <-> (q_{k-1} and x_{k-1}==y_{k-1})."""
    cls = []
    prev = None  # None means 'true'
    for x, y in zip(xs, ys):
        if x == y:
            continue
        # prefix equal -> x <= y
        if prev is None:
            cls.append([-x, y])
        else:
            cls.append([-prev, -x, y])
        q = vm.new()
        # q <-> prev and (x <-> y)
        if prev is None:
            cls.append([-q, -x, y]); cls.append([-q, x, -y])
            cls.append([q, x, y]); cls.append([q, -x, -y])
        else:
            cls.append([-q, prev])
            cls.append([-q, -x, y]); cls.append([-q, x, -y])
            cls.append([q, -prev, x, y]); cls.append([q, -prev, -x, -y])
        prev = q
    return cls


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--state', required=True)
    ap.add_argument('--sym', default='archived', choices=['none', 'archived', 'alt'])
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--subset', default='', help='comma-separated core indices (default all)')
    ap.add_argument('--timeout', type=float, default=0, help='seconds (interrupt), 0 = none')
    ap.add_argument('--out', default='')
    ap.add_argument('--dimacs', default='')
    a = ap.parse_args()
    cores = json.load(open(a.state))['cores']
    idx = list(range(len(cores))) if not a.subset else [int(s) for s in a.subset.split(',')]
    cores = [cores[k] for k in idx]
    t0 = time.time()
    cls, vm, E, g1, g2, g3, info = build(a.P, a.B, cores, a.sym)
    tb = time.time() - t0
    print(f'build {tb:.1f}s; cores used {len(cores)}', flush=True)
    if a.dimacs:
        with open(a.dimacs, 'w') as f:
            f.write(f'p cnf {vm.n} {len(cls)}\n')
            for c in cls:
                f.write(' '.join(map(str, c)) + ' 0\n')
    from pysat.solvers import Solver
    res = None
    t1 = time.time()
    with Solver(name=a.solver, bootstrap_with=cls) as s:
        if a.timeout > 0:
            import threading
            timer = threading.Timer(a.timeout, lambda: s.interrupt())
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            except Exception as ex:  # solvers without interrupt support
                print('solve_limited unsupported, falling back:', ex, flush=True)
                res = s.solve()
            timer.cancel()
        else:
            res = s.solve()
        ts = time.time() - t1
        verdict = {True: 'SAT', False: 'UNSAT', None: 'UNKNOWN(timeout)'}[res]
        print(f'solver={a.solver} sym={a.sym} -> {verdict} in {ts:.1f}s', flush=True)
        model = s.get_model() if res else None
    out = {'solver': a.solver, 'sym': a.sym, 'P': a.P, 'B': a.B, 'cores_used': idx, 'verdict': verdict,
           'solve_seconds': ts, 'build_seconds': tb, 'info': info}
    if model is not None:
        ms = set(l for l in model if l > 0)
        out['edges'] = [k for k, v in E.items() if v in ms]
        out['groups'] = [[u] for u, v in g1.items() if v in ms] + [list(k) for k, v in g2.items() if v in ms] + \
                        [list(k) for k, v in g3.items() if v in ms]
    if a.out:
        json.dump(out, open(a.out, 'w'), default=list, indent=1)


if __name__ == '__main__':
    main()
