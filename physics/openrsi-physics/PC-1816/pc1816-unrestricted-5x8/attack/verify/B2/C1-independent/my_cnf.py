#!/usr/bin/env python3
"""Independent CNF for the 4x11 steered-basis model (written from the model semantics, no track code).

Model (P Alice settings, 3 outcomes each; vertices (x, i)):
  * edge variables on cross-setting pairs (G-adjacency);
  * structural rules: no 4-cycle of cross pairs; at most 2 neighbours of a vertex inside another
    setting; no 'hexagon' (the 6 non-permutation pairs of two settings all adjacent);
  * Bob groups: T1(u) (12), T2(u,v) for every cross pair (needs the edge), T3 for every triple on
    3 distinct settings (needs the 3 edges); at most B groups selected (cardinality: totalizer,
    a different encoding from the track's sequential counter);
  * word w (one outcome per setting) is excluded iff some selected group excludes it:
      T1(u): u in w and u has a neighbour in w;   T2(u,v) = T1(u) or T1(v);
      T3(T): some q in T, q in w, q has a neighbour in w; or T disjoint from w and every q in T has a
             neighbour in w;
    every word must be excluded.
  * every relabelling image of every blocked core is forbidden (images generated here);
  * optional lex-leader symmetry breaking with a DIFFERENT variable order and DIFFERENT generators
    from the track (sound: the formula is invariant under relabelling settings/outcomes, and the
    lex-least member of an orbit satisfies x <=_lex sigma(x) for every group element sigma).
"""
import argparse
import itertools
import json
import random
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def all_relabellings(P):
    for sp in itertools.permutations(range(P)):
        for ops in itertools.product(itertools.permutations(range(3)), repeat=P):
            yield sp, ops


def core_images(C, P):
    """All images of the edge set C under relabellings (settings: injective maps of the used settings)."""
    used = sorted({u[0] for e in C for u in e})
    imgs = set()
    for tgt in itertools.permutations(range(P), len(used)):
        smap = dict(zip(used, tgt))
        for ops in itertools.product(itertools.permutations(range(3)), repeat=len(used)):
            omap = dict(zip(used, ops))
            img = []
            for u, v in C:
                a = (smap[u[0]], omap[u[0]][u[1]])
                b = (smap[v[0]], omap[v[0]][v[1]])
                img.append((a, b) if a < b else (b, a))
            imgs.add(frozenset(img))
    return imgs


def build(P, B, cores, lex_mode='none', lex_seed=0, n_random=0, card_enc='totalizer'):
    pool = IDPool()
    clauses = []
    V = [(x, i) for x in range(P) for i in range(3)]
    cross = [(a, b) for a, b in itertools.combinations(V, 2) if a[0] != b[0]]

    def E(a, b):
        if a > b:
            a, b = b, a
        assert a[0] != b[0]
        return pool.id(('E', a, b))

    for a, b in cross:
        E(a, b)
    # (1) no 4-cycle: enumerate cycles as vertex sequences, dedupe by edge set
    seen = set()
    for q in itertools.permutations(V, 4):
        es = [(q[k], q[(k + 1) % 4]) for k in range(4)]
        if any(a[0] == b[0] for a, b in es):
            continue
        key = frozenset(frozenset(e) for e in es)
        if key in seen:
            continue
        seen.add(key)
        clauses.append([-E(a, b) for a, b in es])
    n_c4 = len(seen)
    # (2) at most two neighbours in another setting
    for u in V:
        for x in range(P):
            if x != u[0]:
                clauses.append([-E(u, (x, j)) for j in range(3)])
    # (3) no hexagon
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            clauses.append([-E((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]])
    n_struct = len(clauses)

    # groups
    groups = []  # (var, members, kind)
    for u in V:
        groups.append((pool.id(('T1', u)), (u,), 1))
    for a, b in cross:
        g = pool.id(('T2', a, b))
        groups.append((g, (a, b), 2))
        clauses.append([-g, E(a, b)])
    tri = []
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) != 3:
            continue
        g = pool.id(('T3',) + T)
        groups.append((g, T, 3))
        tri.append((g, T))
        for a, b in itertools.combinations(T, 2):
            clauses.append([-g, E(a, b)])
    gvars = [g for g, _, _ in groups]
    # served(u) <-> OR of selected groups containing u
    S = {u: pool.id(('S', u)) for u in V}
    for u in V:
        mem = [g for g, m, _ in groups if u in m]
        clauses.append([-S[u]] + mem)
        for g in mem:
            clauses.append([S[u], -g])
    enc = {'totalizer': EncType.totalizer, 'seqcounter': EncType.seqcounter,
           'sortnetwrk': EncType.sortnetwrk, 'kmtotalizer': EncType.kmtotalizer}[card_enc]
    card = CardEnc.atmost(lits=gvars, bound=B, vpool=pool, encoding=enc)
    clauses.extend(card.clauses)

    # coverage of each word
    for t in itertools.product(range(3), repeat=P):
        w = [(x, t[x]) for x in range(P)]
        wset = set(w)
        reasons = []
        for u in w:
            r = pool.id(('R', t, u))
            reasons.append(r)
            clauses.append([-r, S[u]])
            clauses.append([-r] + [E(u, z) for z in w if z != u])
        for g, T in tri:
            if wset & set(T):
                continue
            r = pool.id(('R3', t, T))
            reasons.append(r)
            clauses.append([-r, g])
            for q in T:
                clauses.append([-r] + [E(q, z) for z in w if z[0] != q[0]])
        clauses.append(reasons)
    n_base = len(clauses)

    # blocked cores
    n_img = []
    allimgs = set()
    for C in cores:
        imgs = core_images(C, P)
        n_img.append(len(imgs))
        allimgs |= imgs
    for img in allimgs:
        clauses.append([-E(a, b) for a, b in sorted(img)])

    # lex-leader
    n_lex = 0
    if lex_mode != 'none':
        rng = random.Random(lex_seed)
        order = list(cross)
        if lex_mode == 'reverse':
            order = order[::-1]
        elif lex_mode == 'shuffle':
            rng.shuffle(order)
        xs = [E(a, b) for a, b in order]
        elems = []
        # generators: outcome transpositions (0 1), (0 2) in each setting; setting transpositions (0 x)
        for x in range(P):
            for (i, j) in ((0, 1), (0, 2)):
                m = {(x, i): (x, j), (x, j): (x, i)}
                elems.append(m)
        for x in range(1, P):
            m = {}
            for i in range(3):
                m[(0, i)] = (x, i)
                m[(x, i)] = (0, i)
            elems.append(m)
        for _ in range(n_random):
            sp = list(range(P))
            rng.shuffle(sp)
            ops = [rng.sample(range(3), 3) for _ in range(P)]
            elems.append({(x, i): (sp[x], ops[x][i]) for x in range(P) for i in range(3)})
        for k, m in enumerate(elems):
            ys = [E(m.get(a, a), m.get(b, b)) for a, b in order]
            eq = [pool.id(('LEQ', k, j)) for j in range(len(xs) + 1)]
            clauses.append([eq[0]])
            for j, (xv, yv) in enumerate(zip(xs, ys)):
                if xv == yv:
                    clauses.append([-eq[j], eq[j + 1]])
                    continue
                clauses.append([-eq[j], -xv, yv])            # x_j <= y_j while equal so far
                clauses.append([-eq[j], xv, yv, eq[j + 1]])  # equal (both 0) -> still equal
                clauses.append([-eq[j], -xv, -yv, eq[j + 1]])  # equal (both 1) -> still equal
                n_lex += 3
    info = {'vars': pool.top, 'clauses': len(clauses), 'n_c4_clauses': n_c4, 'n_struct': n_struct,
            'n_groups': len(gvars), 'n_base': n_base, 'images_per_core': n_img,
            'sum_images': sum(n_img), 'union_images': len(allimgs), 'n_lex_clauses': n_lex}
    return clauses, pool, info, cross, groups


def decode(model, pool, cross, groups):
    ms = set(l for l in model if l > 0)
    edges = [(a, b) for a, b in cross if pool.id(('E', a, b)) in ms]
    sel = [m for g, m, _ in groups if g in ms]
    return edges, sel


def check_solution(edges, sel, P, B, cores):
    """Semantic re-check of a decoded solution, independent of the CNF."""
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    es = {frozenset(e) for e in edges}
    problems = []
    if len(sel) > B:
        problems.append('too many groups')
    for m in sel:
        for a, b in itertools.combinations(m, 2):
            if frozenset((a, b)) not in es:
                problems.append(f'group {m} lacks edge')
    for t in itertools.product(range(3), repeat=P):
        w = set((x, t[x]) for x in range(P))
        def nb(q):
            return bool(adj.get(q, set()) & w)
        ok = False
        for m in sel:
            if any(q in w and nb(q) for q in m):
                ok = True
            elif len(m) == 3 and not (w & set(m)) and all(nb(q) for q in m):
                ok = True
            if ok:
                break
        if not ok:
            problems.append(f'word {t} not excluded')
            break
    for C in cores:
        for img in core_images(C, P):
            if all(frozenset(e) in es for e in img):
                problems.append('contains a core image')
                break
    return problems


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--state', required=True)
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--cores', default='all', help="'all', 'none', or comma list of indices")
    ap.add_argument('--drop', default='', help='comma list of core indices to drop')
    ap.add_argument('--lex', default='shuffle', choices=['none', 'natural', 'reverse', 'shuffle'])
    ap.add_argument('--lex-seed', type=int, default=12345)
    ap.add_argument('--n-random', type=int, default=0)
    ap.add_argument('--card', default='totalizer')
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--out', default=None)
    ap.add_argument('--dimacs', default=None)
    a = ap.parse_args()
    allcores = [[tuple(map(tuple, e)) for e in C] for C in json.load(open(a.state))['cores']]
    if a.cores == 'all':
        idx = list(range(len(allcores)))
    elif a.cores == 'none':
        idx = []
    else:
        idx = [int(s) for s in a.cores.split(',')]
    drop = {int(s) for s in a.drop.split(',') if s}
    idx = [k for k in idx if k not in drop]
    cores = [allcores[k] for k in idx]
    t0 = time.time()
    clauses, pool, info, cross, groups = build(a.P, a.B, cores, a.lex, a.lex_seed, a.n_random, a.card)
    info['build_seconds'] = round(time.time() - t0, 1)
    info.update({'P': a.P, 'B': a.B, 'core_indices': idx, 'lex': a.lex, 'lex_seed': a.lex_seed,
                 'n_random': a.n_random, 'card': a.card, 'solver': a.solver})
    print(json.dumps(info), flush=True)
    if a.dimacs:
        with open(a.dimacs, 'w') as f:
            f.write(f'p cnf {pool.top} {len(clauses)}\n')
            for c in clauses:
                f.write(' '.join(map(str, c)) + ' 0\n')
    from pysat.solvers import Solver
    t1 = time.time()
    with Solver(name=a.solver, bootstrap_with=clauses) as s:
        ok = s.solve()
        info['solve_seconds'] = round(time.time() - t1, 1)
        info['result'] = 'SAT' if ok else 'UNSAT'
        if ok:
            edges, sel = decode(s.get_model(), pool, cross, groups)
            info['solution'] = {'edges': edges, 'groups': sel}
            info['solution_problems'] = check_solution(edges, sel, a.P, a.B, cores)
    print(json.dumps({k: info[k] for k in ('result', 'solve_seconds')}), flush=True)
    if 'solution' in info:
        print('solution groups', len(info['solution']['groups']), 'edges', len(info['solution']['edges']),
              'problems', info['solution_problems'], flush=True)
    if a.out:
        json.dump(info, open(a.out, 'w'), indent=1, default=list)


if __name__ == '__main__':
    main()
