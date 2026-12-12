#!/usr/bin/env python3
"""Independent adversarial re-check of claim C1-a-new (PC-1816).

Claim: in the 22-basis Eisenstein library at Phi_3 (Alice and Bob both measure
rank-one orthonormal bases drawn from the 57 rays with coordinates in
{0} u {6th roots of unity}), the unblocked 6-subsets of Alice bases number 144,
each needs exactly 9 library Bob bases (LP = integer cover = 9), and 93 of them
contain none of the three Cabello 5-subsets {0,10,13,18,21}, {0,11,14,16,19},
{0,12,15,17,20} (lib_check indexing), e.g. {0,10,11,12,16,19}.

Code path (shares nothing with lib_check.py / unblocked6.py / followup):
  * Z[zeta] arithmetic in the basis (1, zeta), zeta^2 = zeta - 1 (zeta = e^{i pi/3});
    rays = projective classes of ALL 342 nonzero vectors in {0, zeta^k}^3, found by
    exact proportionality; bases = triangles of the exact Hermitian-orthogonality graph.
  * second, independent zero test: complex floats with the margin |z| < 1/2, which is
    rigorous because a nonzero element of Z[zeta] has |z|^2 = a^2+ab+b^2 >= 1.
  * the lib_check indexing is only READ from lib_check_results.json
    ('bases_as_exponent_tuples') and matched against my own bases.
  * exclusion is computed with 729-bit word BITSETS (Python ints): for Bob basis y,
    outcome b, the surviving words are an intersection of cylinder sets.
  * min cover: lower bound by an exact LP-dual certificate (Fractions), upper bound by an
    explicit cover found with pysat Glucose4 + sequential-counter encoding, re-verified.

Usage: python -B c1a_verify.py LIB_CHECK_RESULTS_JSON OUT_JSON
"""
import itertools
import json
import sys
import time
from collections import Counter
from fractions import Fraction

import numpy as np

# ---------------------------------------------------------------- Z[zeta]
def zmul_zeta(z):
    a, b = z            # (a + b zeta) * zeta = a zeta + b (zeta - 1)
    return (-b, a + b)


ZP = [(1, 0)]
for _ in range(5):
    ZP.append(zmul_zeta(ZP[-1]))
assert zmul_zeta(ZP[-1]) == (1, 0)          # zeta^6 = 1


def zadd(u, v):
    return (u[0] + v[0], u[1] + v[1])


def znorm(z):           # |a + b zeta|^2 = a^2 + ab + b^2
    a, b = z
    return a * a + a * b + b * b


# entries: None (0) or k in Z6 (zeta^k)
def herm(u, v):         # sum conj(u_i) v_i
    s = (0, 0)
    for p, q in zip(u, v):
        if p is not None and q is not None:
            s = zadd(s, ZP[(q - p) % 6])
    return s


def bil(u, v):          # sum u_i v_i
    s = (0, 0)
    for p, q in zip(u, v):
        if p is not None and q is not None:
            s = zadd(s, ZP[(p + q) % 6])
    return s


def cvec(u):
    z = np.exp(1j * np.pi / 3)
    return np.array([0 if p is None else z ** p for p in u])


def nrm2(u):
    return sum(1 for p in u if p is not None)


# ---------------------------------------------------------------- library
def build_library():
    vecs = [v for v in itertools.product([None, 0, 1, 2, 3, 4, 5], repeat=3)
            if any(p is not None for p in v)]
    assert len(vecs) == 342

    def scale(v, k):
        return tuple(None if p is None else (p + k) % 6 for p in v)

    classes = {}
    for v in vecs:
        orbit = frozenset(scale(v, k) for k in range(6))
        classes.setdefault(orbit, v)
    rays = []
    for orbit in classes:
        reps = [v for v in orbit if next(p for p in v if p is not None) == 0]
        assert len(reps) == 1
        rays.append(reps[0])
    rays.sort(key=lambda v: tuple(-1 if p is None else p for p in v))
    n = len(rays)
    assert n == 57, n
    H = np.zeros((n, n), bool)
    Bz = np.zeros((n, n), bool)
    for i in range(n):
        for j in range(n):
            hz = herm(rays[i], rays[j]) == (0, 0)
            bz = bil(rays[i], rays[j]) == (0, 0)
            # independent float test with a rigorous margin
            fh = abs(np.vdot(cvec(rays[i]), cvec(rays[j]))) < 0.5
            fb = abs(np.dot(cvec(rays[i]), cvec(rays[j]))) < 0.5
            assert hz == fh and bz == fb
            H[i, j], Bz[i, j] = hz, bz
    bases = set()
    for i in range(n):
        for j in range(i + 1, n):
            if not H[i, j]:
                continue
            for k in range(j + 1, n):
                if H[i, k] and H[j, k]:
                    bases.add((i, j, k))
    bases = sorted(bases)
    assert len(bases) == 22, len(bases)
    return rays, H, Bz, bases


def map_lib_check_indexing(rays, bases, path):
    d = json.load(open(path))
    lib = d['bases_as_exponent_tuples']
    assert len(lib) == 22
    ray_idx = {r: i for i, r in enumerate(rays)}
    mine = {frozenset(b): t for t, b in enumerate(bases)}
    order = []       # order[lib_index] = basis triple (my ray indices)
    for t in lib:
        key = frozenset(ray_idx[tuple(None if p is None else int(p) for p in r)] for r in t)
        assert key in mine, t
        order.append(tuple(sorted(key)))
    assert len(set(order)) == 22
    return order


# ---------------------------------------------------------------- exclusion via bitsets
def make_cyl(m):
    """cyl[i][mask] = bitset of words (a_0..a_{m-1}, index sum a_i 3^i) with a_i in mask."""
    W = 3 ** m
    cyl = []
    for i in range(m):
        per = [0, 0, 0]
        for w in range(W):
            per[(w // 3 ** i) % 3] |= 1 << w
        row = []
        for mask in range(8):
            s = 0
            for a in range(3):
                if mask >> a & 1:
                    s |= per[a]
            row.append(s)
        cyl.append(row)
    return cyl, (1 << W) - 1


def allowed_table(lib_bases, Bz):
    """allowed[x][y][b] = 3-bit mask of Alice outcomes a of basis x with
    alpha_{x,a}^T beta_{y,b} != 0 (positive probability at Phi_3)."""
    nb = len(lib_bases)
    al = [[[0] * 3 for _ in range(nb)] for _ in range(nb)]
    for x in range(nb):
        for y in range(nb):
            for b in range(3):
                m = 0
                for a in range(3):
                    if not Bz[lib_bases[x][a], lib_bases[y][b]]:
                        m |= 1 << a
                al[x][y][b] = m
    return al


def excluded_sets(S, al, cyl, ALL, nb):
    ex = []
    for y in range(nb):
        notex = 0
        for b in range(3):
            s = ALL
            for i, x in enumerate(S):
                s &= cyl[i][al[x][y][b]]
                if not s:
                    break
            notex |= s
        ex.append(ALL & ~notex)
    return ex


def clauses_from(ex, W):
    cl = [0] * W
    for y, e in enumerate(ex):
        while e:
            low = e & -e
            w = low.bit_length() - 1
            cl[w] |= 1 << y
            e ^= low
    return cl


# ---------------------------------------------------------------- covers / certificates
def find_cover(clauses, nb, k):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    enc = CardEnc.atmost(lits=list(range(1, nb + 1)), bound=k, top_id=nb,
                         encoding=EncType.seqcounter)
    with Solver(name='glucose4', bootstrap_with=enc.clauses) as s:
        for c in set(clauses):
            s.add_clause([y + 1 for y in range(nb) if c >> y & 1])
        if not s.solve():
            return None
        mdl = s.get_model()
        return [y for y in range(nb) if mdl[y] > 0]


def is_cover(clauses, chosen):
    m = sum(1 << y for y in chosen)
    return all(c & m for c in clauses)


def minimal_clauses(clauses):
    cs = sorted(set(clauses), key=lambda c: bin(c).count('1'))
    out = []
    for c in cs:
        if not any((d & c) == d for d in out):
            out.append(c)
    return out


def lp_dual_certificate(clauses, nb):
    """max sum mu_c s.t. for every y: sum_{c ∋ y} mu_c <= 1, mu >= 0, over minimal
    clauses; returns exact Fractions verified by exact arithmetic."""
    from scipy.optimize import linprog
    cs = minimal_clauses(clauses)
    A = np.array([[c >> y & 1 for c in cs] for y in range(nb)], float)
    res = linprog(-np.ones(len(cs)), A_ub=A, b_ub=np.ones(nb), bounds=[(0, None)] * len(cs),
                  method='highs-ds')
    assert res.status == 0
    mu = [Fraction(v).limit_denominator(720) for v in res.x]
    mu = [m if m > 0 else Fraction(0) for m in mu]
    # exact verification
    for y in range(nb):
        col = sum(m for m, c in zip(mu, cs) if c >> y & 1)
        assert col <= 1, (y, col)
    val = sum(mu)
    support = [(c, m) for c, m in zip(cs, mu) if m]
    return val, support, -res.fun, len(cs)


def greedy_packing(clauses, tries=200, seed=0):
    """Search for pairwise-disjoint clauses (integer dual).  Heuristic: randomized
    greedy on minimal clauses, smallest first."""
    import random
    rng = random.Random(seed)
    cs = minimal_clauses(clauses)
    best = []
    for t in range(tries):
        order = sorted(cs, key=lambda c: (bin(c).count('1'), rng.random()))
        used, pick = 0, []
        for c in order:
            if not (c & used):
                pick.append(c)
                used |= c
        if len(pick) > len(best):
            best = pick
    return best


# ---------------------------------------------------------------- main
def main(lib_json, out):
    t0 = time.time()
    rays, H, Bz, bases = build_library()
    lb = map_lib_check_indexing(rays, bases, lib_json)
    nb = 22
    al = allowed_table(lb, Bz)
    rep = {'n_rays': len(rays), 'n_bases': len(bases),
           'lib_bases_rays': [[list(rays[i]) for i in t] for t in lb]}

    # 5-subsets
    cyl5, ALL5 = make_cyl(5)
    unb5 = []
    for S in itertools.combinations(range(nb), 5):
        ex = excluded_sets(S, al, cyl5, ALL5, nb)
        u = 0
        for e in ex:
            u |= e
        if u == ALL5:
            unb5.append(list(S))
    rep['unblocked_5subsets'] = unb5
    print('unblocked 5-subsets:', unb5, round(time.time() - t0, 1), flush=True)

    # 6-subsets
    cyl6, ALL6 = make_cyl(6)
    unb6 = []
    n6 = 0
    for S in itertools.combinations(range(nb), 6):
        n6 += 1
        ex = excluded_sets(S, al, cyl6, ALL6, nb)
        u = 0
        for e in ex:
            u |= e
        if u == ALL6:
            unb6.append((S, ex))
    rep['n_6subsets'] = n6
    rep['n_unblocked_6'] = len(unb6)
    print('6-subsets:', n6, 'unblocked:', len(unb6), round(time.time() - t0, 1), flush=True)

    cab = [frozenset(c) for c in ([0, 10, 13, 18, 21], [0, 11, 14, 16, 19], [0, 12, 15, 17, 20])]
    assert sorted(map(sorted, cab)) == sorted(unb5), 'unblocked 5-subsets differ from Cabello list'
    rows = []
    for S, ex in unb6:
        cl = clauses_from(ex, 3 ** 6)
        assert all(cl), 'unblocked but a word has an empty clause?'
        cov = find_cover(cl, nb, 9)
        assert cov is not None and len(cov) <= 9 and is_cover(cl, cov)
        assert find_cover(cl, nb, 8) is None      # SAT says no 8-cover (redundant with dual)
        val, support, lpf, ncs = lp_dual_certificate(cl, nb)
        pack = greedy_packing(cl)
        rows.append({'alice': list(S),
                     'contains_cabello': any(c <= set(S) for c in cab),
                     'cover9': cov, 'dual_value_exact': str(val), 'lp_float': lpf,
                     'n_distinct_clauses': len(set(cl)), 'n_minimal_clauses': ncs,
                     'dual_support_size': len(support),
                     'dual_denominators': sorted({m.denominator for _, m in support}),
                     'greedy_disjoint_packing_size': len(pack),
                     'clause_size_hist': {str(k): v for k, v in sorted(
                         Counter(bin(c).count('1') for c in cl).items())}})
        assert val == 9, (S, val)
    rep['rows'] = rows
    rep['n_contains_cabello'] = sum(r['contains_cabello'] for r in rows)
    rep['n_noncabello'] = sum(not r['contains_cabello'] for r in rows)
    rep['example_0_10_11_12_16_19'] = next((r for r in rows if r['alice'] == [0, 10, 11, 12, 16, 19]), None)
    rep['all_dual_values'] = sorted({r['dual_value_exact'] for r in rows})
    rep['all_cover_sizes'] = sorted({len(r['cover9']) for r in rows})
    rep['packing9_count'] = sum(r['greedy_disjoint_packing_size'] >= 9 for r in rows)
    rep['seconds'] = round(time.time() - t0, 1)
    json.dump(rep, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in rep.items() if k not in ('rows', 'lib_bases_rays')}, indent=1))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
