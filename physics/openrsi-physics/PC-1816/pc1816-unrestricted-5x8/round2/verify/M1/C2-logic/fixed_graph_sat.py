#!/usr/bin/env python3
"""Stronger combinatorial (vanishing-pattern) test of fixed witness graphs (claim C2).

For a fixed witness graph (all its edges forced to be G-adjacent; other pairs free, so coincidental
extra incidences are allowed), decide by SAT whether the following sound rules are consistent:
  * track M1's closure CNF (closure_enc.Enc: 12 schemas) with chosen L, PM, PJ, distinct rays,
    and its optional expansion schema through the K-orthonormal settings (sum X_i X_i^* = K^-1);
  * graph_sat rule 2 (<= 2 neighbours in another setting) and, with distinct rays, rules 1 and 3;
  * NEW (not in M1 or B1): expansion through every orthogonal triangle {t1,t2,t3} of the fixed graph
    (pairwise u^* v = 0, so sum t t^*/|t|^2 = I):
        v^* K^m w = sum_i (v^* K^p t_i)(t_i^* K^(m-p) w) / |t_i|^2,
    hence if v^*K^m w = 0 and two terms vanish (each through one factor), so does the third:
        -l_i | -l_j | -R(v,w,m) | R(v,t_k,p) | R(t_k,w,m-p)
    (a factor t^*K^p t never vanishes and is omitted).
UNSAT means the graph is refuted by these combinatorial rules; SAT means it is not.

usage: fixed_graph_sat.py witness.json idx cover|model [--distinct] [--L 3 --PM 2 --PJ 2 --E 0 --T 0]
"""
import argparse
import itertools
import json
import os
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
ROOT = os.path.abspath(os.path.join(TRACK, '..', '..', '..'))
for p in (os.path.join(ROOT, 'nonmax'), TRACK):
    if p not in sys.path:
        sys.path.insert(0, p)


def tup(e):
    u, v = tuple(e[0]), tuple(e[1])
    return (u, v) if u < v else (v, u)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('file')
    ap.add_argument('idx', type=int)
    ap.add_argument('which', choices=['cover', 'model'])
    ap.add_argument('--distinct', action='store_true')
    ap.add_argument('--L', type=int, default=3)
    ap.add_argument('--PM', type=int, default=2)
    ap.add_argument('--PJ', type=int, default=2)
    ap.add_argument('--E', type=int, default=0)
    ap.add_argument('--T', type=int, default=0, help='triangle-expansion exponent bound (0: off)')
    a = ap.parse_args()
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    import closure_enc as CE
    d = json.load(open(a.file))
    P = d['P']
    w = d['witnesses'][a.idx]
    edges = sorted({tup(e) for e in w[a.which + '_edges']})
    pool = IDPool()

    def ev(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))
    V = [(x, i) for x in range(P) for i in range(3)]
    enc = CE.Enc(P, ev, pool, a.L, a.PM, a.PJ, distinct=a.distinct, expand=a.E)
    cl = enc.clauses()
    clauses = [c for v in cl.values() for c in v]
    # graph rules
    for u in V:
        for x in range(P):
            if x != u[0]:
                clauses.append([-ev(u, (x, i)) for i in range(3)])
    if a.distinct:
        for quad in itertools.combinations(V, 4):
            p_, q_, r_, s_ = quad
            for cyc in ((p_, q_, r_, s_), (p_, q_, s_, r_), (p_, r_, q_, s_)):
                pairs = [(cyc[0], cyc[1]), (cyc[1], cyc[2]), (cyc[2], cyc[3]), (cyc[3], cyc[0])]
                if all(x[0] != y[0] for x, y in pairs):
                    clauses.append([-ev(x, y) for x, y in pairs])
        for x, y in itertools.combinations(range(P), 2):
            for perm in itertools.permutations(range(3)):
                clauses.append([-ev((x, i), (y, j)) for i in range(3) for j in range(3) if j != perm[i]])
    # fixed edges
    for u, v in edges:
        clauses.append([ev(u, v)])
    # triangle expansion
    es = set(edges)
    tris = [T for T in itertools.combinations(V, 3) if all(tup((s, t)) in es for s, t in itertools.combinations(T, 2))]
    ntri = 0
    if a.T:
        Lt = min(a.T, a.L)
        seen = set()
        for T in tris:
            for v, wv in itertools.permutations(V, 2):
                for m in range(-Lt, Lt + 1):
                    for p in range(-Lt, Lt + 1):
                        q = m - p
                        if abs(q) > Lt:
                            continue
                        main = enc.R(v, wv, m)
                        left = lambda t: None if v == t else enc.R(v, t, p)
                        right = lambda t: None if wv == t else enc.R(t, wv, q)
                        for k in range(3):
                            i, j = [s for s in range(3) if s != k]
                            concl = [l for l in (left(T[k]), right(T[k])) if l is not None]
                            for li in (left(T[i]), right(T[i])):
                                if li is None:
                                    continue
                                for lj in (left(T[j]), right(T[j])):
                                    if lj is None:
                                        continue
                                    c = frozenset([-li, -lj, -main] + concl)
                                    if len(c) == 3 + len(concl) and c not in seen:
                                        seen.add(c)
                                        clauses.append(sorted(c))
                                        ntri += 1
    t = time.time()
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        ok = s.solve()
        res = {'file': os.path.basename(a.file), 'idx': a.idx, 'graph': a.which, 'P': P, 'n_edges': len(edges),
               'triangles': [[list(u) for u in T] for T in tris],
               'params': {'distinct': a.distinct, 'L': a.L, 'PM': a.PM, 'PJ': a.PJ, 'E': a.E, 'T': a.T},
               'clauses': len(clauses), 'triangle_expansion_clauses': ntri,
               'result': 'SAT' if ok else 'UNSAT', 'seconds': round(time.time() - t, 1)}
        if ok:
            model = set(l for l in s.get_model() if l > 0)
            res['extra_edges_in_model'] = sum(1 for u, v in itertools.combinations(V, 2)
                                              if u[0] != v[0] and ev(u, v) in model and (u, v) not in es)
    print(json.dumps(res), flush=True)
    out = os.path.join(HERE, 'fixed_graph_results.jsonl')
    with open(out, 'a') as f:
        f.write(json.dumps(res) + '\n')


if __name__ == '__main__':
    main()
