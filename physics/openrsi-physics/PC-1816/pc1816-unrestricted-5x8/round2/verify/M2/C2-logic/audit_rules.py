#!/usr/bin/env python3
"""Independent audit of claim C2 (track M2, round 2): rules of the coincident-ray steered-basis model.

Part A  (exact, combinatorial): enumerate the CLAIMED rule clauses R1', R2, R3', Q1-Q5 from their
        verbal statements with independent code, and compare them, as sets of named literals, with
        the clauses that cmodel.build tags R1, R2, R3, Q1..Q5 (P = 2..5).
Part B  (exact, combinatorial): substitute c = 0 into cmodel's rule clauses and compare with the rule
        clauses of the archived nonmax/graph_sat.py (C4-free, <=2 neighbours, no hexagon), P = 2..5.
Part C  (numerical consistency): my own configuration generator (non-diagonal K, degenerate spectra,
        settings built by shared rays, special lines, pole vectors K t, eigen-alignment, duplicates),
        true relations e/c read off with a tolerance gap check, every rule clause evaluated; extra
        check that every hexagon forces both settings to be K-eigenbases (claimed corollary of R3').
The track's files are imported from the byte-identical copies in ./track_copy.
"""
import argparse
import itertools
import json
import os
import sys
import time
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'track_copy'))
import cmodel as M  # noqa: E402
import graph_sat_archived as GS  # noqa: E402


def verts(P):
    return [(x, i) for x in range(P) for i in range(3)]


def key(u, v):
    return (u, v) if u < v else (v, u)


def L(sign, kind, u, v):
    return (sign, kind) + key(u, v)


def my_rules(P):
    V = verts(P)
    out = {k: set() for k in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')}
    # R1': every 4-cycle on 4 distinct vertices whose consecutive vertices lie in different settings
    for quad in itertools.combinations(V, 4):
        for perm in itertools.permutations(quad):
            if perm[0] != quad[0] or perm[1] > perm[3]:
                continue                       # one representative per cycle (rotation + reflection)
            p, q, r, s = perm
            edges = [(p, q), (q, r), (r, s), (s, p)]
            if any(a[0] == b[0] for a, b in edges):
                continue
            cl = {L(-1, 'e', a, b) for a, b in edges}
            if p[0] != r[0]:
                cl.add(L(+1, 'c', p, r))
            if q[0] != s[0]:
                cl.add(L(+1, 'c', q, s))
            out['R1'].add(frozenset(cl))
    # R2: at most two neighbours of u in another setting
    for u in V:
        for x in range(P):
            if x != u[0]:
                out['R2'].add(frozenset(L(-1, 'e', u, (x, i)) for i in range(3)))
    # R3': hexagon between x and y with bijection pi => c(x_i, y_pi(i)) for every i
    for x in range(P):
        for y in range(P):
            if x == y:
                continue
            for pi in itertools.permutations(range(3)):
                hexa = {L(-1, 'e', (x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]}
                for i in range(3):
                    out['R3'].add(frozenset(hexa | {L(+1, 'c', (x, i), (y, pi[i]))}))
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    for u, v in cross:                                                    # Q1
        out['Q1'].add(frozenset({L(-1, 'c', u, v), L(-1, 'e', u, v)}))
    for u in V:                                                           # Q2
        for y in range(P):
            if y != u[0]:
                for j, k in itertools.combinations(range(3), 2):
                    out['Q2'].add(frozenset({L(-1, 'c', u, (y, j)), L(-1, 'c', u, (y, k))}))
    for u in V:                                                           # Q3
        for v in V:
            for w in V:
                if len({u[0], v[0], w[0]}) == 3:
                    out['Q3'].add(frozenset({L(-1, 'c', u, v), L(-1, 'c', v, w), L(+1, 'c', u, w)}))
    for u, v in cross:                                                    # Q4
        for w in V:
            if w[0] not in (u[0], v[0]):
                out['Q4'].add(frozenset({L(-1, 'c', u, v), L(-1, 'e', u, w), L(+1, 'e', v, w)}))
                out['Q4'].add(frozenset({L(-1, 'c', u, v), L(+1, 'e', u, w), L(-1, 'e', v, w)}))
    for x in range(P):                                                    # Q5
        for y in range(P):
            if x == y:
                continue
            for (i, j), (i2, j2) in itertools.permutations(itertools.product(range(3), repeat=2), 2):
                if i == i2 or j == j2:
                    continue
                i3, j3 = 3 - i - i2, 3 - j - j2
                out['Q5'].add(frozenset({L(-1, 'c', (x, i), (y, j)), L(-1, 'c', (x, i2), (y, j2)),
                                         L(+1, 'c', (x, i3), (y, j3))}))
    return out


def named(cl, id2obj):
    s = []
    for lit in cl:
        obj = id2obj[abs(lit)]
        assert obj[0] in ('e', 'c'), obj
        s.append((1 if lit > 0 else -1, obj[0], obj[1], obj[2]))
    return frozenset(s)


def part_A_B(Ps):
    res = {}
    for P in Ps:
        clauses, pool, info = M.build(P, 3, coinc=True, card=False)
        id2obj = {v: k for k, v in pool.obj2id.items()}
        tracked = {k: [] for k in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')}
        for cl, t in zip(clauses, info['tags']):
            if t in tracked:
                tracked[t].append(named(cl, id2obj))
        mine = my_rules(P)
        rA = {}
        for k in tracked:
            S = set(tracked[k])
            rA[k] = {'cmodel_clauses': len(tracked[k]), 'cmodel_distinct': len(S), 'independent': len(mine[k]),
                     'equal': S == mine[k], 'only_cmodel': len(S - mine[k]), 'only_independent': len(mine[k] - S)}
        # also: no other clause family of cmodel consists only of e/c literals (rules hidden elsewhere?)
        other_ec = Counter()
        for cl, t in zip(clauses, info['tags']):
            if t in tracked:
                continue
            if all(id2obj.get(abs(l), ('aux',))[0] in ('e', 'c') for l in cl):
                other_ec[t] += 1
        # Part B: c = 0 specialisation vs archived graph_sat rules
        spec = set()
        for k in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5'):
            for cl in tracked[k]:
                if any(s < 0 and kind == 'c' for s, kind, _, _ in cl):
                    continue                    # satisfied when every c = 0
                spec.add(frozenset(l for l in cl if l[1] == 'e'))
        cnf, gpool, V, cross = GS.build(P, 3, None, True, symbreak=False)
        gid = {v: k for k, v in gpool.obj2id.items()}
        arch = set()
        for cl in cnf.clauses:
            if all(gid.get(abs(l), ('aux',))[0] == 'e' for l in cl):
                arch.add(frozenset((1 if l > 0 else -1, 'e', gid[abs(l)][1], gid[abs(l)][2]) for l in cl))
        rB = {'specialised_rule_clauses': len(spec), 'archived_rule_clauses': len(arch), 'equal': spec == arch,
              'only_specialised': len(spec - arch), 'only_archived': len(arch - spec)}
        res[P] = {'A_encoding_vs_claimed_rules': rA, 'other_families_with_only_e_c_literals': dict(other_ec),
                  'B_c0_vs_archived': rB}
        print(P, json.dumps(res[P]), flush=True)
    return res


# ---------------------------------------------------------------------------------------------- Part C
def rand_pd(rng):
    kind = rng.integers(5)
    if kind == 0:
        ev = np.exp(rng.normal(scale=1.5, size=3))
    elif kind == 1:
        ev = np.array([1.0, 1.0, np.exp(rng.normal(scale=1.5))])
    elif kind == 2:
        ev = np.ones(3)
    elif kind == 3:
        ev = np.array([1.0, 3.0, 9.0])
    else:
        ev = np.exp(rng.uniform(-4, 4, size=3))
    Q, R = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    if rng.random() < 0.3:
        Q = np.eye(3, dtype=complex)
    Q = Q * (np.diag(R) / abs(np.diag(R))) if rng.random() < 0.7 else Q
    K = (Q * ev) @ Q.conj().T
    return (K + K.conj().T) / 2


def herm_perp(p, q):
    return np.conj(np.cross(p, q))


def complete(K, x0, x1):
    x2 = herm_perp(K @ x0, K @ x1)
    return [x0, x1, x2]


def in_kcomp_perp(K, x0, t):
    """vector in the K-complement of x0 (v^* K x0 = 0) that is Hermitian-orthogonal to t."""
    return herm_perp(K @ x0, t)


def random_kcomp(K, x0, rng):
    """random vector of the K-complement plane of x0 (Hermitian-orthogonal to K x0)."""
    r = rng.normal(size=3) + 1j * rng.normal(size=3)
    return herm_perp(K @ x0, r)


def kgs(K, vs):
    """K-Gram-Schmidt of 3 independent vectors."""
    out = []
    for v in vs:
        w = v.astype(complex).copy()
        for o in out:
            w = w - (np.vdot(o, K @ w) / np.vdot(o, K @ o)) * o
        out.append(w)
    return out


def eigen_setting(K, rng):
    w, Q = np.linalg.eigh(K)
    cols = [Q[:, k] for k in rng.permutation(3)]
    mode = rng.integers(3)
    if mode == 0:
        return cols
    if mode == 1:      # keep one eigenvector, rotate in the complementary eigen-plane (K-orthonormality kept by kgs)
        a = cols[0]
        th = [0, np.pi / 4, np.pi / 3, np.arctan(np.sqrt(2)), rng.uniform(0, np.pi)][rng.integers(5)]
        b = np.cos(th) * cols[1] + np.sin(th) * np.exp(1j * rng.uniform(0, 6.3)) * cols[2]
        return kgs(K, [a, b, cols[2]])
    # degenerate eigenspace rotation (only meaningful if degenerate), else plain eigenbasis
    return cols


def build_config(P, rng):
    K = rand_pd(rng)
    S = []        # settings: list of 3 vectors
    pool = []     # existing steered vectors
    for x in range(P):
        mech = rng.integers(7) if x > 0 else rng.integers(2)
        if mech == 0:
            U, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            w, Q = np.linalg.eigh(K)
            Kmh = (Q / np.sqrt(w)) @ Q.conj().T
            X = [Kmh @ U[:, k] for k in range(3)]
        elif mech == 1:
            X = eigen_setting(K, rng)
        elif mech == 2:        # duplicate an earlier setting
            X0 = S[rng.integers(len(S))]
            X = [X0[k] * np.exp(1j * rng.uniform(0, 6.3)) for k in rng.permutation(3)]
        elif mech == 3:        # share a ray, second vector perpendicular to an existing vector
            x0 = pool[rng.integers(len(pool))]
            t = pool[rng.integers(len(pool))]
            x1 = in_kcomp_perp(K, x0, t)
            if np.linalg.norm(x1) < 1e-9:
                x1 = random_kcomp(K, x0, rng)
            X = complete(K, x0, x1)
        elif mech == 4:        # special line: common perpendicular of two existing vectors
            t1, t2 = pool[rng.integers(len(pool))], pool[rng.integers(len(pool))]
            x0 = herm_perp(t1, t2)
            if np.linalg.norm(x0) < 1e-9:
                x0 = pool[rng.integers(len(pool))]
            t3 = pool[rng.integers(len(pool))]
            x1 = in_kcomp_perp(K, x0, t3)
            if np.linalg.norm(x1) < 1e-9:
                x1 = random_kcomp(K, x0, rng)
            X = complete(K, x0, x1)
        elif mech == 5:        # pole vector K t (orthogonal to the K-complement of t)
            t = pool[rng.integers(len(pool))]
            x0 = K @ t
            t3 = pool[rng.integers(len(pool))]
            x1 = in_kcomp_perp(K, x0, t3)
            if np.linalg.norm(x1) < 1e-9:
                x1 = random_kcomp(K, x0, rng)
            X = complete(K, x0, x1)
        else:                  # share a ray with an earlier setting and take a pole/eigen second vector
            x0 = pool[rng.integers(len(pool))]
            w, Q = np.linalg.eigh(K)
            cand = [Q[:, k] for k in range(3)] + [K @ p for p in pool[:6]]
            x1 = cand[rng.integers(len(cand))]
            x1 = x1 - (np.vdot(x0, K @ x1) / np.vdot(x0, K @ x0)) * x0      # K-project out x0
            if np.linalg.norm(x1) < 1e-9:
                x1 = random_kcomp(K, x0, rng)
            X = complete(K, x0, x1)
        X = [v / np.linalg.norm(v) for v in X]
        # sanity: K-orthogonal within the setting, independent
        for a, b in itertools.combinations(range(3), 2):
            na = np.sqrt(abs(np.vdot(X[a], K @ X[a])) * abs(np.vdot(X[b], K @ X[b])))
            if abs(np.vdot(X[a], K @ X[b])) > 1e-8 * na:
                return None
        if abs(np.linalg.det(np.array(X).T)) < 1e-6:
            return None
        S.append(X)
        pool.extend(X)
    return K, S


def compile_clauses(fam_sets, var_index):
    fams, Ls, Ss = [], [], []
    for f, cls in fam_sets.items():
        for cl in cls:
            fams.append(f)
            Ls.append([var_index[(kind, u, v)] for s, kind, u, v in cl])
            Ss.append([s for s, kind, u, v in cl])
    m = max(len(l) for l in Ls)
    LA = np.zeros((len(Ls), m), int)
    SA = np.zeros((len(Ls), m), int)
    for k, (l, s) in enumerate(zip(Ls, Ss)):
        LA[k, :len(l)] = l
        SA[k, :len(s)] = s
    return np.array(fams), LA, SA


def part_C(P, trials, seed):
    rng = np.random.default_rng(seed)
    V = verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    var_index = {}
    for u, v in cross:
        var_index[('e', u, v)] = len(var_index)
        var_index[('c', u, v)] = len(var_index)
    mine = my_rules(P)
    fams, LA, SA = compile_clauses(mine, var_index)
    valid = SA != 0
    NPOS = (SA > 0).sum(axis=1)
    r1_split = Counter()
    viol = Counter()
    exercised = Counter()
    stats = Counter()
    hexagon_checks = Counter()
    worst_gap = 1.0
    ambiguous_configs = 0
    done = 0
    t0 = time.time()
    while done < trials:
        cfg = build_config(P, rng)
        if cfg is None:
            stats['rejected_generation'] += 1
            continue
        K, S = cfg
        X = {(x, i): S[x][i] for x in range(P) for i in range(3)}
        val = np.zeros(len(var_index) + 1, bool)
        amb = False
        ne = nc = 0
        for u, v in cross:
            ipc = np.vdot(X[v], X[u])
            ip = abs(ipc)                                  # cos of the angle (unit vectors)
            sn = np.linalg.norm(X[u] - ipc * X[v])         # sin of the angle, computed without cancellation
            e = ip < 1e-8
            c = sn < 1e-8
            if (not e and ip < 1e-5) or (not c and sn < 1e-5):
                amb = True
                worst_gap = min(worst_gap, ip if ip < 0.5 else sn)
            val[var_index[('e', u, v)]] = e
            val[var_index[('c', u, v)]] = c
            ne += e
            nc += c
        if amb:
            ambiguous_configs += 1
            continue
        stats['e'] += ne
        stats['c'] += nc
        done += 1
        vals = val[LA]
        lit_true = np.where(SA > 0, vals, ~vals) & valid
        sat = lit_true.any(axis=1)
        prem = np.where((SA < 0) & valid, vals, True).all(axis=1)
        for f in np.unique(fams[~sat]):
            viol[str(f)] += int(np.sum(fams[~sat] == f))
        for f in np.unique(fams[prem]):
            exercised[str(f)] += int(np.sum(fams[prem] == f))
        # corollary of R3': a hexagon between x and y => both settings are K-eigenbases and x_i ~ y_pi(i)
        def ev(u, v):
            return val[var_index[('e',) + key(u, v)]]

        def cv(u, v):
            return val[var_index[('c',) + key(u, v)]]

        for x, y in itertools.permutations(range(P), 2):
            for pi in itertools.permutations(range(3)):
                if all(ev((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]):
                    hexagon_checks['hexagons'] += 1
                    for v in S[y] + S[x]:
                        Kv = K @ v
                        lam = np.vdot(v, Kv) / np.vdot(v, v)
                        if np.linalg.norm(Kv - lam * v) > 1e-6 * np.linalg.norm(Kv):
                            hexagon_checks['not_eigen'] += 1
                    for i in range(3):
                        if not cv((x, i), (y, pi[i])):
                            hexagon_checks['not_coincident'] += 1
        # R1' premises split by the number of surviving c-disjuncts (0: both diagonals inside settings)
        for npos in (0, 1, 2):
            sel = prem & (fams == 'R1') & (NPOS == npos)
            r1_split[npos] += int(sel.sum())
    res = {'P': P, 'trials': trials, 'seed': seed, 'violations': dict(viol), 'premises_exercised': dict(exercised),
           'true_relations_seen': {k: int(v) for k, v in stats.items()}, 'ambiguous_configs_skipped': ambiguous_configs,
           'worst_ambiguous_gap': worst_gap, 'hexagon_corollary': dict(hexagon_checks),
           'R1_premises_by_number_of_c_disjuncts': {str(k): v for k, v in r1_split.items()},
           'families': {k: len(v) for k, v in mine.items()}, 'seconds': round(time.time() - t0, 1)}
    print(json.dumps(res), flush=True)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--part', default='AB')
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--trials', type=int, default=5000)
    ap.add_argument('--seed', type=int, default=2026)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    if a.part == 'AB':
        res = part_A_B([2, 3, 4, 5])
    else:
        res = part_C(a.P, a.trials, a.seed)
    json.dump(res, open(a.out, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
