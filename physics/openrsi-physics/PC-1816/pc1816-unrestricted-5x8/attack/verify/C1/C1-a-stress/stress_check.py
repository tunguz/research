#!/usr/bin/env python3
"""C1-a stress test: third implementation of the two-sided 22-basis Eisenstein
library check at Phi_3 (shares no code with followup/ or attack/povm/verify/).

Differences from the two earlier implementations
  * exact arithmetic in the Z-basis {1, x} of Z[zeta_6], x = exp(i pi/3),
    x^2 = x - 1 (earlier codes used {1, w}, w = exp(2 pi i/3)); every exact
    zero test is cross-checked against the combinatorial rule "a sum of <= 3
    sixth roots of unity vanishes iff it is empty, an antipodal pair, or an
    equilateral triple";
  * rays = orbits of {0, x^k}^3 minus 0 under the six global units (explicit
    orbit computation); bases = Hermitian-orthogonal triples, classified by
    support pattern;
  * physical support at Phi_3: P(a,b|x,y) = |alpha^T beta|^2 / (3 |alpha|^2 |beta|^2),
    so P = 0 iff the bilinear sum vanishes;
  * survivor words found by depth-first search over Alice outcomes with
    pruning (66-bit packed per-Bob-basis outcome masks), which also yields an
    explicit classical strategy (certificate) for every blocked Alice set;
  * covers decided by EXHAUSTIVE enumeration of all Bob subsets of the given
    size (numpy bit operations), no SAT/MILP/branching solver;
  * positive control: exact quantum probabilities (Fractions) and classical
    value of Cabello's images by full enumeration of all 3^5 x 3^9 deterministic
    strategy pairs.
Usage: python -B stress_check.py OUTDIR
"""
import itertools
import json
import sys
import time
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np

# x^k in the basis {1, x}, x = exp(i pi / 3), x^2 = x - 1, x^3 = -1
XP = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def esum(exps):
    s0 = s1 = 0
    for k in exps:
        p = XP[k % 6]
        s0 += p[0]
        s1 += p[1]
    return s0, s1


def comb_zero(exps):
    e = sorted(k % 6 for k in exps)
    if len(e) == 0:
        return True
    if len(e) == 1:
        return False
    if len(e) == 2:
        return (e[1] - e[0]) % 6 == 3
    if len(e) == 3:
        return any(sorted([(k) % 6, (k + 2) % 6, (k + 4) % 6]) == e for k in range(6))
    raise ValueError


def zero(exps):
    z = esum(exps) == (0, 0)
    assert z == comb_zero(exps), exps
    return z


def norm2_of(s):            # |p + q x|^2 = p^2 + p q + q^2
    p, q = s
    return p * p + p * q + q * q


def herm(u, v):             # <u, v> = sum conj(u_i) v_i
    return [b - a for a, b in zip(u, v) if a is not None and b is not None]


def bil(u, v):              # u^T v = sum u_i v_i
    return [a + b for a, b in zip(u, v) if a is not None and b is not None]


def build_library():
    vecs = [v for v in itertools.product([None, 0, 1, 2, 3, 4, 5], repeat=3)
            if any(c is not None for c in v)]
    assert len(vecs) == 342
    seen, rays = set(), []
    for v in vecs:
        if v in seen:
            continue
        orbit = {tuple(None if c is None else (c + s) % 6 for c in v) for s in range(6)}
        assert len(orbit) == 6
        seen |= orbit
        rays.append(min(orbit, key=lambda t: tuple(-1 if c is None else c for c in t)))
    assert len(seen) == 342 and len(rays) == 57
    n = len(rays)
    H = [[zero(herm(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    for i in range(n):
        assert not H[i][i]
    bases = [t for t in itertools.combinations(range(n), 3)
             if H[t[0]][t[1]] and H[t[0]][t[2]] and H[t[1]][t[2]]]
    NZ = [[not zero(bil(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    # numerical sanity (labelled): exact tests agree with floating point
    z = np.exp(1j * np.pi / 3)
    C = np.array([[0 if c is None else z ** c for c in r] for r in rays])
    assert np.array_equal(np.abs(C.conj() @ C.T) < 1e-9, np.array(H))
    assert np.array_equal(np.abs(C @ C.T) > 1e-9, np.array(NZ))
    return rays, bases, NZ


def classify(rays, bases):
    def pat(t):
        return tuple(sorted(sum(c is None for c in rays[r]) for r in t))
    out = {}
    for t in bases:
        out[str(pat(t))] = out.get(str(pat(t)), 0) + 1
    return out


class Model:
    def __init__(self, rays, bases, NZ):
        self.rays, self.bases, self.NZ = rays, bases, NZ
        self.nb = len(bases)
        # packed[r]: bit 3*y + b set iff ray r (Alice) is NOT bilinear-orthogonal to
        # outcome b of Bob basis y, i.e. P > 0 for that pair.
        self.packed = []
        for r in range(len(rays)):
            m = 0
            for y, t in enumerate(bases):
                for b in range(3):
                    if NZ[r][t[b]]:
                        m |= 1 << (3 * y + b)
            self.packed.append(m)
        self.low = sum(1 << (3 * y) for y in range(self.nb))
        self.full = (1 << (3 * self.nb)) - 1

    def alive_all(self, m):
        return ((m | (m >> 1) | (m >> 2)) & self.low) == self.low

    def survivors(self, S, first_only=False):
        """DFS: count Alice words on settings S that survive all 22 Bob bases."""
        rays_of = [self.bases[x] for x in S]
        a = len(S)
        count = 0
        first = None
        stack = [(0, self.full, ())]
        while stack:
            d, m, word = stack.pop()
            if d == a:
                count += 1
                if first is None:
                    first = (word, m)
                    if first_only:
                        break
                continue
            for o in range(3):
                mm = m & self.packed[rays_of[d][o]]
                if self.alive_all(mm):
                    stack.append((d + 1, mm, word + (o,)))
        return count, first

    def clauses(self, S):
        """Distinct minimal sets (22-bit) of Bob bases excluding each Alice word."""
        rays_of = [self.bases[x] for x in S]
        cl = set()
        for word in itertools.product(range(3), repeat=len(S)):
            m = self.full
            for x, o in enumerate(word):
                m &= self.packed[rays_of[x][o]]
            c = 0
            for y in range(self.nb):
                if (m >> (3 * y)) & 7 == 0:
                    c |= 1 << y
            cl.add(c)
        cl = sorted(cl, key=lambda c: bin(c).count('1'))
        minimal = []
        for c in cl:
            if not any((d & c) == d for d in minimal):
                minimal.append(c)
        return minimal


_SUBSETS = {}


def subsets_of_size(nb, k):
    if k not in _SUBSETS:
        arr = np.fromiter((sum(1 << y for y in t) for t in itertools.combinations(range(nb), k)),
                          dtype=np.int64, count=comb(nb, k))
        _SUBSETS[k] = arr
    return _SUBSETS[k]


def count_covers(minimal, nb, k):
    T = subsets_of_size(nb, k)
    ok = np.ones(T.shape[0], dtype=bool)
    for c in minimal:
        if c == 0:
            return 0, None
        ok &= (T & c) != 0
        if not ok.any():
            return 0, None
    idx = np.flatnonzero(ok)
    ex = [y for y in range(nb) if (int(T[idx[0]]) >> y) & 1] if len(idx) else None
    return int(len(idx)), ex


def exact_probabilities(rays, alice_basis, bob_basis):
    P = [[None] * 3 for _ in range(3)]
    for a in range(3):
        for b in range(3):
            u, v = rays[alice_basis[a]], rays[bob_basis[b]]
            nu = sum(c is not None for c in u)
            nv = sum(c is not None for c in v)
            P[a][b] = Fraction(norm2_of(esum(bil(u, v))), 3 * nu * nv)
    return P


def positive_control(model, S, T):
    rays, bases = model.rays, model.bases
    V = np.zeros((len(S), len(T), 3, 3), dtype=np.int64)
    for i, x in enumerate(S):
        for j, y in enumerate(T):
            P = exact_probabilities(rays, bases[x], bases[y])
            tot = sum(sum(r) for r in P)
            assert tot == 1, tot
            for a in range(3):
                for b in range(3):
                    V[i, j, a, b] = int(P[a][b] > 0)
    # all 3^|T| Bob strategies as an array of answers
    bob = np.array(list(itertools.product(range(3), repeat=len(T))), dtype=np.int64)   # (3^9, 9)
    best = 0
    perfect = 0
    for w in itertools.product(range(3), repeat=len(S)):
        score = np.zeros(bob.shape[0], dtype=np.int64)
        for j in range(len(T)):
            col = np.zeros(3, dtype=np.int64)
            for i in range(len(S)):
                col += V[i, j, w[i], :]
            score += col[bob[:, j]]
        mx = int(score.max())
        best = max(best, mx)
        perfect += int((score == len(S) * len(T)).sum())
    return {'pairs': len(S) * len(T), 'max_pairs_won_classically': best,
            'perfect_classical_strategy_pairs': perfect,
            'quantum_prob_sums_exactly_1': True,
            'accepted_cells': int(V.sum())}


def main(outdir):
    out = Path(outdir)
    t0 = time.time()
    rays, bases, NZ = build_library()
    nb = len(bases)
    assert nb == 22
    # symmetry facts used by the shape reduction
    assert all(NZ[i][j] == NZ[j][i] for i in range(57) for j in range(57))   # party swap
    conj_ray = {r: rays.index(min({tuple(None if c is None else (-c + s) % 6 for c in r) for s in range(6)},
                                  key=lambda t: tuple(-1 if c is None else c for c in t)))
                for r in rays}
    bset = {frozenset(t) for t in bases}
    assert all(frozenset(conj_ray[rays[i]] for i in t) in bset for t in bases)   # conj closure
    model = Model(rays, bases, NZ)
    report = {'rays': len(rays), 'bases': nb, 'basis_support_patterns(#zeros per vector)': classify(rays, bases),
              'bases_as_exponent_tuples': [[list(rays[i]) for i in t] for t in bases]}
    print(json.dumps({'rays': 57, 'bases': nb, 'patterns': report['basis_support_patterns(#zeros per vector)']}),
          flush=True)

    # ---- survivor DFS over all Alice subsets of size 1..6 ----
    certs = {}
    unblocked = {}
    survivor_hist = {}
    for a in range(1, 7):
        ts = time.time()
        nblk = 0
        unb = []
        hist = {}
        lines = []
        for S in itertools.combinations(range(nb), a):
            cnt, first = model.survivors(S)
            hist[cnt] = hist.get(cnt, 0) + 1
            if cnt:
                nblk += 1
                word, m = first
                resp = [next(b for b in range(3) if (m >> (3 * y + b)) & 1) for y in range(nb)]
                lines.append(' '.join(map(str, S)) + ' | ' + ''.join(map(str, word)) + ' | ' + ''.join(map(str, resp)))
            else:
                unb.append(list(S))
        certs[a] = lines
        unblocked[a] = unb
        survivor_hist[a] = hist
        rec = {'alice_size': a, 'subsets': comb(nb, a), 'blocked': nblk, 'unblocked': len(unb),
               'min_survivors_over_blocked': min([k for k in hist if k > 0], default=None),
               'seconds': round(time.time() - ts, 2)}
        print(json.dumps(rec), flush=True)
        report.setdefault('dfs', []).append(rec)
    with open(out / 'blocked_certificates.txt', 'w') as f:
        f.write('# Alice subset (basis indices, this file\'s basis order) | surviving word (outcome per setting) '
                '| Bob response b(y) for y = 0..21 with P(a_x,b_y|x,y) > 0 for every x\n')
        for a in range(1, 7):
            for ln in certs[a]:
                f.write(ln + '\n')
    # downward-closure consistency: every 5-subset of a blocked 6-subset is blocked
    unb5 = {tuple(s) for s in unblocked[5]}
    unb6 = {tuple(s) for s in unblocked[6]}
    sup = {tuple(sorted(set(s) | {z})) for s in unb5 for z in range(nb) if z not in s}
    report['unblocked_is_upward_closed_5_to_6'] = sup <= unb6
    report['n_unblocked6_containing_unblocked5'] = len(sup & unb6)
    report['unblocked_5_subsets'] = sorted(unb5)
    report['unblocked_6_subsets'] = sorted(unb6)

    # ---- exhaustive cover enumeration for the unblocked Alice subsets ----
    cov = []
    for a, ks in [(5, (8, 9)), (6, (7, 8, 9))]:
        for S in unblocked[a]:
            minimal = model.clauses(S)
            row = {'alice': S, 'n_minimal_clauses': len(minimal)}
            for k in ks:
                c, ex = count_covers(minimal, nb, k)
                row[f'covers_of_size_{k}'] = c
                if k == 9:
                    row['example_cover_9'] = ex
            cov.append(row)
    report['cover_enumeration'] = cov
    summ = {
        '5-subsets: total covers of size 8': sum(r.get('covers_of_size_8', 0) for r in cov if len(r['alice']) == 5),
        '5-subsets: subsets with a size-9 cover': sum(r['covers_of_size_9'] > 0 for r in cov if len(r['alice']) == 5),
        '6-subsets: total covers of size 7': sum(r['covers_of_size_7'] for r in cov if len(r['alice']) == 6),
        '6-subsets: total covers of size 8': sum(r['covers_of_size_8'] for r in cov if len(r['alice']) == 6),
        '6-subsets: subsets with a size-9 cover': sum(r['covers_of_size_9'] > 0 for r in cov if len(r['alice']) == 6),
    }
    report['cover_summary'] = summ
    print(json.dumps(summ), flush=True)

    # ---- positive control on each unblocked 5-subset with an explicit 9-cover ----
    pcs = []
    for r in cov:
        if len(r['alice']) == 5 and r['covers_of_size_9']:
            res = positive_control(model, r['alice'], r['example_cover_9'])
            res.update({'alice': r['alice'], 'bob': r['example_cover_9'],
                        'n_size9_covers': r['covers_of_size_9']})
            pcs.append(res)
            print(json.dumps(res), flush=True)
    report['positive_control_5x9'] = pcs
    report['total_seconds'] = round(time.time() - t0, 2)
    json.dump(report, open(out / 'stress_results.json', 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1])
