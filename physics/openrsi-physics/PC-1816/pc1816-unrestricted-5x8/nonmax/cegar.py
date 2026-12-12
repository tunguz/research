#!/usr/bin/env python3
"""Counterexample-guided search: SAT over G-adjacency graphs + numerical realizability.

Each SAT solution (edges + Bob groups covering all Alice words) is reduced to a
minimal covering edge set and tested for realizability with a Schmidt-rank-3
state.  If it is not realizable, a minimal unrealizable core is extracted by a
deletion filter, re-confirmed with more starts, and blocked under all
relabellings of settings and outcomes.  A realizable solution is verified
directly from the probabilities of the explicit state and measurements.
"""
import argparse
import itertools
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from pysat.solvers import Solver

import embed as EM
import graph_sat as GS
import real3 as R2
import realize as R1


def adjacency(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def excluded(t, grp, adj):
    tset = set(t)

    def nb(q):
        return bool(adj.get(q, set()) & tset)

    if len(grp) == 1:
        return grp[0] in tset and nb(grp[0])
    if len(grp) == 2:
        u, v = grp
        return nb(u) and nb(v) and (u in tset or v in tset)
    return all(nb(q) for q in grp)


def covers(edges, groups, P):
    adj = adjacency(edges)
    for w in itertools.product(range(3), repeat=P):
        t = [(x, w[x]) for x in range(P)]
        if not any(excluded(t, g, adj) for g in groups):
            return False
    return True


def canon(e):
    u, v = e
    return (u, v) if u < v else (v, u)


def minimize(edges, groups, P):
    req = {canon((u, v)) for g in groups for u, v in itertools.combinations(g, 2)}
    cur = sorted({canon(e) for e in edges})
    for e in list(cur):
        if e in req:
            continue
        trial = [f for f in cur if f != e]
        if covers(trial, groups, P):
            cur = trial
    return cur


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1), parts


def core(edges, pool, starts):
    cur = list(edges)
    k = 0
    while k < len(cur):
        trial = cur[:k] + cur[k + 1:]
        ce, Pc, _ = compress(trial)
        ok, c, z = R2.test(ce, Pc, pool, starts)
        if not ok:
            cur = trial
        else:
            k += 1
    return cur


def images(core_edges, P):
    parts = sorted({u[0] for e in core_edges for u in e})
    out = set()
    for f in itertools.permutations(range(P), len(parts)):
        fm = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            pm = dict(zip(parts, perms))
            out.add(frozenset(canon(((fm[u[0]], pm[u[0]][u[1]]), (fm[v[0]], pm[v[0]][v[1]])))
                              for u, v in core_edges))
    return out


def verify(z, Pc, parts, groups, P, seed=0):
    U_c, g, _ = R2.unpack(z, Pc)
    rng = np.random.default_rng(seed)
    U = []
    for x in range(P):
        if x in parts:
            U.append(U_c[parts.index(x)])
        else:
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            U.append(Q)
    U = np.array(U)
    lam = np.sqrt(g / g.sum())
    S = {(x, i): lam * np.conj(U[x][:, i]) for x in range(P) for i in range(3)}
    bob = [R1.complete([S[tuple(u)] for u in grp]) for grp in groups]
    surv, maxz, minnz = R1.check_game(U, lam, bob)
    return surv, maxz, minnz, U, lam, bob


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--E', type=int, default=None)
    ap.add_argument('--starts', type=int, default=32)
    ap.add_argument('--confirm', type=int, default=96)
    ap.add_argument('--workers', type=int, default=32)
    ap.add_argument('--iters', type=int, default=1000)
    ap.add_argument('--state', default='cegar_state.json')
    ap.add_argument('--lex', action='store_true', help='lex-leader symmetry breaking')
    ap.add_argument('--lazy-above', type=int, default=0,
                    help='cores with more images than this are blocked lazily (needs --lex)')
    ap.add_argument('--extra-cores', default='', help='comma-separated state files whose cores are preloaded')
    a = ap.parse_args()

    cnf, ids, V, cross = GS.build(a.P, a.B, a.E, True, not a.lex)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = canon((u, v))
        return ids.id(('e', u, v))

    if a.lex:
        import symbreak
        for c in symbreak.clauses(a.P, ev, ids):
            solver.add_clause(c)

    state = {'cores': [], 'found': []}
    if os.path.exists(a.state):
        state = json.load(open(a.state))
    lazy = []

    def block(C):
        nimg = 1
        parts = {u[0] for e in C for u in e}
        for k in range(len(parts)):
            nimg *= (a.P - k) * 6
        if a.lex and a.lazy_above and nimg > a.lazy_above:
            lazy.append(C)
            solver.add_clause([-ev(u, v) for u, v in C])
            return 1
        imgs = images(C, a.P)
        for img in imgs:
            solver.add_clause([-ev(u, v) for u, v in img])
        return len(imgs)

    pre = [C for f in a.extra_cores.split(',') if f for C in json.load(open(f))['cores']]
    for C in state['cores'] + pre:
        block([tuple(map(tuple, e)) for e in C])
    print(f'reloaded {len(state["cores"])} cores, preloaded {len(pre)}, lazy {len(lazy)}', flush=True)

    t0 = time.time()
    with Pool(a.workers) as pool:
        for it in range(a.iters):
            if not solver.solve():
                print(f'[{time.time()-t0:7.0f}s] UNSAT after {len(state["cores"])} cores', flush=True)
                state['unsat'] = True
                break
            edges, groups = GS.decode(solver.get_model(), ids, V, cross)
            edges = minimize(edges, groups, a.P)
            hit = None
            for C in lazy:
                img = EM.embed(C, edges)
                if img is not None:
                    hit = img
                    break
            if hit is not None:
                solver.add_clause([-ev(u, v) for u, v in hit])
                continue
            ce, Pc, parts = compress(edges)
            ok, c, z = R2.test(ce, Pc, pool, a.starts)
            if ok:
                surv, maxz, minnz, U, lam, bob = verify(z, Pc, parts, groups, a.P)
                print(f'[{time.time()-t0:7.0f}s] it {it}: REALIZABLE {len(edges)} edges, {len(groups)} groups, '
                      f'classical survivors {len(surv)} (max zero {maxz:.1e}, min nonzero {minnz:.1e})', flush=True)
                state['found'].append({'edges': edges, 'groups': groups, 'z': z.tolist(), 'Pc': Pc, 'parts': parts,
                                       'survivors': len(surv)})
                json.dump(state, open(a.state, 'w'), default=list)
                solver.add_clause([-ev(u, v) for u, v in edges])
                if len(surv) == 0:
                    print('GAME FOUND', flush=True)
                    break
                continue
            C = core(edges, pool, a.starts)
            cc, Pcc, _ = compress(C)
            ok2, c2, _ = R2.test(cc, Pcc, pool, a.confirm, seed0=10_000)
            if ok2:
                print(f'[{time.time()-t0:7.0f}s] it {it}: core turned realizable on recheck; blocking solution only', flush=True)
                solver.add_clause([-ev(u, v) for u, v in edges])
                continue
            nimg = block(C)
            imgs = range(nimg)
            state['cores'].append(C)
            json.dump(state, open(a.state, 'w'), default=list)
            print(f'[{time.time()-t0:7.0f}s] it {it}: {len(edges)} edges {len(groups)} groups -> core of {len(C)} edges '
                  f'on {Pcc} settings (residual^2 {c2:.1e}), {len(imgs)} images; cores {len(state["cores"])}', flush=True)
    json.dump(state, open(a.state, 'w'), default=list)


if __name__ == '__main__':
    main()
