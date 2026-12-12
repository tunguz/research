#!/usr/bin/env python3
"""Second, independently written cross-check of nonmax/graph_sat.py against the steered-basis
model semantics (adversarial re-test of claim C8, part 2).

Differences from track B2's model_crosscheck.py:
  * own semantic predicate (bitmask implementation, written from the graph_sat docstring:
    Bob outcome vectors of T1(u) = {s_u, q, q'}, T2(u,v) = {s_u, s_v, p}, T3 = {s_u, s_v, s_w};
    zero sets N(u) for a steered state s_u, {u} for a generic q in s_u-perp, {u, v} for p = perp);
  * other seeds; samples biased towards T3 groups (forced by assumptions) so that the
    'tri_extra' coverage path (word disjoint from the triangle) is actually exercised, and the
    number of words covered ONLY through that path is counted;
  * mutations of several kinds incl. R2/R3 pattern injection inside part 1;
  * also run for P=5, B=8 (the 5x8 encoding uses the same builder).

usage: c8_crosscheck.py --P 4 --B 11 --samples 20000 --seed 11 --out FILE
"""
import argparse
import itertools
import json
import random
import sys
import time
import os

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'nonmax'))
sys.path.insert(0, NONMAX)


def semantic(P, B, E, groups):
    """Return (ok, reason, n_words_only_tri_extra)."""
    V = [(x, i) for x in range(P) for i in range(3)]
    idx = {v: k for k, v in enumerate(V)}
    nb = [0] * len(V)
    for u, v in E:
        if u[0] == v[0]:
            return False, 'same-setting edge', 0
        nb[idx[u]] |= 1 << idx[v]
        nb[idx[v]] |= 1 << idx[u]
    # graph rules
    n = len(V)
    for a in range(n):
        for c in range(a + 1, n):
            common = nb[a] & nb[c]
            if bin(common).count('1') >= 2:
                return False, 'C4', 0
    for u in range(n):
        for x in range(P):
            if x == V[u][0]:
                continue
            m = sum(1 << idx[(x, i)] for i in range(3))
            if nb[u] & m == m:
                return False, 'deg3', 0
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            if all(nb[idx[(x, i)]] >> idx[(y, j)] & 1 for i in range(3) for j in range(3) if j != pi[i]):
                return False, 'hexagon', 0
    if len(groups) > B:
        return False, 'too many', 0
    zsets = []
    tri_groups = []
    for g in groups:
        gi = [idx[tuple(v)] for v in g]
        if len(set(V[q][0] for q in gi)) != len(gi):
            return False, 'group setting clash', 0
        for p, q in itertools.combinations(gi, 2):
            if not nb[p] >> q & 1:
                return False, 'group edge missing', 0
        if len(gi) == 1:
            u = gi[0]
            zsets.append([nb[u], 1 << u, 1 << u])
        elif len(gi) == 2:
            u, v = gi
            zsets.append([nb[u], nb[v], (1 << u) | (1 << v)])
        else:
            zsets.append([nb[q] for q in gi])
            tri_groups.append(gi)
    served = 0
    for g in groups:
        for v in g:
            served |= 1 << idx[tuple(v)]
    only_tri = 0
    for t in itertools.product(range(3), repeat=P):
        wm = sum(1 << idx[(x, t[x])] for x in range(P))
        if not any(all(z & wm for z in Z) for Z in zsets):
            return False, 'uncovered', 0
        # served-edge path?
        served_path = any((served >> idx[(x, t[x])] & 1) and (nb[idx[(x, t[x])]] & wm) for x in range(P))
        if not served_path:
            only_tri += 1
    return True, 'ok', only_tri


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--samples', type=int, default=20000)
    ap.add_argument('--seed', type=int, default=11)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    P, B = a.P, a.B
    cnf, ids, Vv, cross = GS.build(P, B, None, True, False)
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    evar = {tuple(sorted((u, v))): ids.id(('e', min(u, v), max(u, v))) for u, v in cross}
    gv = {}
    for u in Vv:
        gv[(u,)] = ids.id(('g1', u))
    for u, v in cross:
        gv[(u, v)] = ids.id(('g2', u, v))
    for T in itertools.combinations(Vv, 3):
        if len({t[0] for t in T}) == 3:
            gv[T] = ids.id(('g3',) + T)
    g3keys = [k for k in gv if len(k) == 3]
    rng = random.Random(a.seed)

    def cnf_accepts(E, G):
        Es = {tuple(sorted(e)) for e in E}
        Gs = {tuple(sorted(g)) for g in G}
        ass = [(v if k in Es else -v) for k, v in evar.items()]
        ass += [(v if k in Gs else -v) for k, v in gv.items()]
        return bool(s.solve(assumptions=ass))

    def sample():
        ass = []
        r = rng.random()
        if r < 0.5:   # force 1-3 triangle groups
            for T in rng.sample(g3keys, rng.randint(1, 3)):
                ass.append(gv[T])
        lits = list(evar.values())
        ass += [l if rng.random() < 0.5 else -l for l in rng.sample(lits, rng.randrange(0, 10))]
        if not s.solve(assumptions=ass):
            return None
        return GS.decode(s.get_model(), ids, Vv, cross)

    st = {'pairs': 0, 'agree': 0, 'disagree': 0, 'cnf_true': 0, 'cnf_false': 0, 'reasons': {},
          'pairs_with_T3': 0, 'accepted_with_T3': 0, 'accepted_needing_tri_extra_path': 0,
          'words_only_tri_extra_total': 0, 'sat_models': 0, 'unsat_assumption_draws': 0}
    bad = []
    t0 = time.time()
    while st['pairs'] < a.samples:
        m = sample()
        if m is None:
            st['unsat_assumption_draws'] += 1
            continue
        st['sat_models'] += 1
        E, G = m
        E = [tuple(sorted(e)) for e in E]
        G = [tuple(sorted(map(tuple, g))) for g in G]
        variants = [(E, G)]
        for _ in range(5):
            E2, G2 = list(E), list(G)
            for _k in range(rng.choice([1, 1, 2, 3])):
                r = rng.random()
                if r < 0.2 and E2:
                    E2.remove(rng.choice(E2))
                elif r < 0.35:
                    e = tuple(sorted(rng.choice(cross)))
                    if e not in E2:
                        E2.append(e)
                elif r < 0.42:   # inject deg-3 pattern
                    u = rng.choice(Vv)
                    x = rng.choice([y for y in range(P) if y != u[0]])
                    E2 += [tuple(sorted((u, (x, i)))) for i in range(3)]
                elif r < 0.49:   # inject hexagon pattern
                    x, y = sorted(rng.sample(range(P), 2))
                    pi = rng.choice(list(itertools.permutations(range(3))))
                    E2 += [((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]]
                elif r < 0.62 and G2:
                    G2.remove(rng.choice(G2))
                elif r < 0.8:
                    G2.append(rng.choice(list(gv)))
                elif r < 0.9 and G2:
                    G2[rng.randrange(len(G2))] = rng.choice(g3keys)
                elif G2:
                    G2[rng.randrange(len(G2))] = rng.choice(list(gv))
            E2 = sorted(set(E2))
            G2 = sorted(set(G2))
            variants.append((E2, G2))
        for E2, G2 in variants:
            ok, why, only_tri = semantic(P, B, E2, G2)
            okc = cnf_accepts(E2, G2)
            st['pairs'] += 1
            st['cnf_true' if okc else 'cnf_false'] += 1
            st['reasons'][why] = st['reasons'].get(why, 0) + 1
            hasT3 = any(len(g) == 3 for g in G2)
            st['pairs_with_T3'] += hasT3
            if ok and hasT3:
                st['accepted_with_T3'] += 1
            if ok and only_tri:
                st['accepted_needing_tri_extra_path'] += 1
                st['words_only_tri_extra_total'] += only_tri
            if okc == ok:
                st['agree'] += 1
            else:
                st['disagree'] += 1
                if len(bad) < 20:
                    bad.append({'E': E2, 'G': G2, 'cnf': okc, 'sem': ok, 'why': why})
    st['seconds'] = round(time.time() - t0, 1)
    json.dump({'P': P, 'B': B, 'seed': a.seed, 'stats': st, 'disagreements': bad}, open(a.out, 'w'), indent=1,
              default=str)
    print(json.dumps(st), flush=True)


if __name__ == '__main__':
    main()
