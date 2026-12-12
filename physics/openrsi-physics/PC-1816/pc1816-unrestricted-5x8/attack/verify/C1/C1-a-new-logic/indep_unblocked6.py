#!/usr/bin/env python3
"""Adversarial, independent re-derivation of claim C1-a-new (PC-1816).

Claim under test: of the 74,613 six-basis Alice subsets of the 22-basis
Eisenstein library (Phi_3, both parties restricted to library bases),
exactly 144 are "unblocked" (every Alice word is excluded by some library
Bob basis); all 144 need exactly 9 library Bob bases (LP = MILP = 9);
93 of them contain none of the three unblocked ("Cabello") 5-subsets,
e.g. {0,10,11,12,16,19} in lib_check indexing.

Shares no code with lib_check.py / unblocked6.py / followup/:
  * exact arithmetic in Z[zeta], zeta = exp(i pi/3), basis {1, zeta},
    zeta^2 = zeta - 1 (lib_check uses exponent tuples and the basis {1, w});
  * rays canonicalised by LAST nonzero entry = 1 (lib_check: first);
  * physical zero test P(a,b|x,y) = |alpha^T beta|^2/3 for Phi_3, i.e. the
    bilinear form, evaluated exactly in Z[zeta];
  * words enumerated with per-Bob-outcome 22-bit kill masks;
  * minimum cover by an own exact branch-and-bound (no SAT, no MILP);
  * LP value certified EXACTLY: explicit integral cover (upper bound) and an
    exact rational dual packing verified with Fractions (lower bound);
  * the unblocked 5-subsets are recomputed here, not hard-coded.
lib_check indexing is used only for reporting; the index map is built by
matching rays against lib_check_results.json (data, read only).

Usage: python -B indep_unblocked6.py OUT.json
"""
import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

# ---------------------------------------------------------------- Z[zeta]
ZERO, ONE, ZETA = (0, 0), (1, 0), (0, 1)


def zmul(x, y):
    a, b = x
    c, d = y
    # (a + b z)(c + d z) = ac + (ad + bc) z + bd (z - 1)
    return (a * c - b * d, a * d + b * c + b * d)


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zconj(x):
    a, b = x
    return (a + b, -b)          # conj(zeta) = 1 - zeta


ROOTS = [ONE]
for _ in range(5):
    ROOTS.append(zmul(ROOTS[-1], ZETA))
assert zmul(ROOTS[-1], ZETA) == ONE and len(set(ROOTS)) == 6
INV = {r: ROOTS[(6 - k) % 6] for k, r in enumerate(ROOTS)}
for r in ROOTS:
    assert zmul(r, INV[r]) == ONE


def bil(u, v):
    s = ZERO
    for x, y in zip(u, v):
        s = zadd(s, zmul(x, y))
    return s


def herm(u, v):
    s = ZERO
    for x, y in zip(u, v):
        s = zadd(s, zmul(zconj(x), y))
    return s


def norm2(x):
    n = zmul(x, zconj(x))
    assert n[1] == 0
    return n[0]


def to_c(u):
    z = np.exp(1j * np.pi / 3)
    return np.array([x[0] + x[1] * z for x in u], dtype=complex)


def canon(u):
    last = [x for x in u if x != ZERO][-1]
    c = INV[last]
    return tuple(zmul(c, x) for x in u)


def same_ray(u, v):
    return canon(u) == canon(v)


# ---------------------------------------------------------------- library
def build_library():
    rays = sorted({canon(u) for u in itertools.product([ZERO] + ROOTS, repeat=3)
                   if any(x != ZERO for x in u)})
    assert len(rays) == 57
    n = len(rays)
    H = [[herm(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    Bz = [[bil(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    # float sanity
    for i in range(n):
        for j in range(n):
            ui, uj = to_c(rays[i]), to_c(rays[j])
            assert H[i][j] == (abs(np.vdot(ui, uj)) < 1e-9)
            assert Bz[i][j] == (abs(np.dot(ui, uj)) < 1e-9)
    bases = [t for t in itertools.combinations(range(n), 3)
             if H[t[0]][t[1]] and H[t[0]][t[2]] and H[t[1]][t[2]]]
    assert len(bases) == 22
    return rays, bases, Bz


def lib_check_order(rays, bases, json_path):
    """perm[k] = my basis index of lib_check basis k (match by rays)."""
    data = json.load(open(json_path))
    lib = data['bases_as_exponent_tuples']
    assert len(lib) == 22
    perm = []
    for t in lib:
        vecs = [tuple(ZERO if e is None else ROOTS[e % 6] for e in v) for v in t]
        cand = [m for m, bb in enumerate(bases)
                if sorted(canon(v) for v in vecs) == sorted(rays[i] for i in bb)]
        assert len(cand) == 1
        perm.append(cand[0])
    assert sorted(perm) == list(range(22))
    return perm


# ---------------------------------------------------------------- words
def kill_masks(rays, bases, Bz):
    """K[x][a][b] = 22-bit mask of Bob bases y whose outcome b is killed
    (alpha^T beta = 0) by Alice basis x outcome a."""
    nb = len(bases)
    K = np.zeros((nb, 3, 3), dtype=np.uint32)
    for x, bx in enumerate(bases):
        for a in range(3):
            for y, by in enumerate(bases):
                for b in range(3):
                    if Bz[bx[a]][by[b]]:
                        K[x, a, b] |= np.uint32(1 << y)
    return K


def exclusion_masks(S, K):
    """E[w] = mask of Bob bases excluding Alice word w (words in lexicographic
    order of outcome tuples over the settings S)."""
    cur = np.zeros((1, 3), dtype=np.uint32)
    for x in S:
        cur = (cur[:, None, :] | K[x][None, :, :]).reshape(-1, 3)
    return cur[:, 0] & cur[:, 1] & cur[:, 2]


def popcount(m):
    return bin(m).count('1')


def minimal_rows(rows):
    rows = sorted(set(rows), key=popcount)
    keep = []
    for r in rows:
        if not any((k & r) == k for k in keep):
            keep.append(r)
    return keep


def exact_min_cover(rows, nb=22):
    """Exact minimum hitting set, own branch and bound with forbidden sets."""
    rows = minimal_rows(rows)
    best = [nb + 1, None]
    full = (1 << nb) - 1

    def lower_bound(unhit, allowed):
        used, lb = 0, 0
        for r in sorted(unhit, key=lambda r: popcount(r & allowed)):
            ra = r & allowed
            if ra & used == 0:
                used |= ra
                lb += 1
        return lb

    def rec(chosen, k, forbidden, cand_rows):
        unhit = [r for r in cand_rows if r & chosen == 0]
        if not unhit:
            if k < best[0]:
                best[0], best[1] = k, chosen
            return
        allowed = full & ~forbidden
        for r in unhit:
            if r & allowed == 0:
                return
        if k + lower_bound(unhit, allowed) >= best[0]:
            return
        r = min(unhit, key=lambda r: popcount(r & allowed))
        opts = [y for y in range(nb) if (r & allowed) >> y & 1]
        f = forbidden
        for y in opts:
            rec(chosen | (1 << y), k + 1, f, unhit)
            f |= (1 << y)

    rec(0, 0, 0, rows)
    return best[0], best[1]


def exact_lp_certificate(rows, cover_mask, nb=22):
    """Return (value, ok, info): exact LP optimum certified by the integral
    cover (primal) and a rational dual packing (sum y_r = value,
    for every Bob basis sum_{r containing it} y_r <= 1, y >= 0)."""
    rows = sorted(set(rows))
    A = np.array([[(m >> y) & 1 for y in range(nb)] for m in rows], float)
    # dual: max 1^T y  s.t. A^T y <= 1, y >= 0
    res = linprog(-np.ones(len(rows)), A_ub=A.T, b_ub=np.ones(nb),
                  bounds=[(0, None)] * len(rows), method='highs')
    assert res.status == 0
    for den in (1, 2, 3, 4, 6, 12, 24, 60, 120, 840, 2520, 27720):
        y = [Fraction(round(v * den), den) for v in res.x]
        if any(v < 0 for v in y):
            continue
        col_ok = all(sum(y[i] for i, m in enumerate(rows) if m >> c & 1) <= 1
                     for c in range(nb))
        if col_ok:
            val = sum(y)
            cov = popcount(cover_mask)
            # cover hits every row
            assert all(m & cover_mask for m in rows)
            return val, (val == cov), {'denominator': den,
                                       'support': sum(1 for v in y if v),
                                       'float_dual': float(-res.fun)}
    return None, False, {'float_dual': float(-res.fun)}


def disjoint_packing(rows, target):
    """Search for `target` rows with pairwise disjoint masks (integral dual)."""
    rows = minimal_rows(rows)
    rows.sort(key=popcount)
    best = []

    def rec(start, used, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = list(chosen)
        if len(best) >= target:
            return True
        for i in range(start, len(rows)):
            if rows[i] & used == 0:
                chosen.append(rows[i])
                if rec(i + 1, used | rows[i], chosen):
                    return True
                chosen.pop()
        return False

    rec(0, 0, [])
    return best


# ---------------------------------------------------------------- main
def main(out):
    t0 = time.time()
    here = Path(__file__).resolve().parent
    root = here.parents[3]
    lib_json = root / 'attack' / 'povm' / 'verify' / 'lib_check_results.json'
    rays, bases_mine, Bz = build_library()
    perm = lib_check_order(rays, bases_mine, lib_json)
    bases = [bases_mine[perm[k]] for k in range(22)]          # lib_check order
    K = kill_masks(rays, bases, Bz)
    report = {'rays': len(rays), 'bases': len(bases)}

    # --- 5-subsets: which are unblocked (recomputed, not hard-coded)
    unb5 = []
    for S in itertools.combinations(range(22), 5):
        E = exclusion_masks(S, K)
        if (E != 0).all():
            unb5.append(S)
    report['unblocked_5_subsets'] = [list(s) for s in unb5]
    print('unblocked 5-subsets:', unb5, flush=True)

    # --- 6-subsets
    unb6 = []
    n6 = 0
    for S in itertools.combinations(range(22), 6):
        n6 += 1
        E = exclusion_masks(S, K)
        if (E != 0).all():
            unb6.append((S, sorted({int(e) for e in E})))
    report['six_subsets_checked'] = n6
    report['n_unblocked_6'] = len(unb6)
    print('6-subsets', n6, 'unblocked', len(unb6), round(time.time() - t0, 1), flush=True)

    recs = []
    for S, rows in unb6:
        k, cmask = exact_min_cover(rows)
        cover = [y for y in range(22) if cmask >> y & 1]
        # verify cover directly against ALL words (not only minimal rows)
        E = exclusion_masks(S, K)
        assert all(int(e) & cmask for e in E)
        val, ok, info = exact_lp_certificate(rows, cmask)
        pack = disjoint_packing(rows, k)
        contains = [list(c) for c in unb5 if set(c) <= set(S)]
        recs.append({'alice': list(S), 'min_cover': k, 'cover': cover,
                     'lp_exact': str(val), 'lp_cert_ok': ok, 'lp_info': info,
                     'disjoint_packing_size': len(pack),
                     'n_distinct_clause_rows': len(rows),
                     'n_minimal_rows': len(minimal_rows(rows)),
                     'contains_unblocked_5_subset': contains})
    report['min_cover_values'] = sorted({r['min_cover'] for r in recs})
    report['lp_exact_values'] = sorted({r['lp_exact'] for r in recs})
    report['all_lp_certs_ok'] = all(r['lp_cert_ok'] for r in recs)
    report['disjoint_packing_sizes'] = sorted({r['disjoint_packing_size'] for r in recs})
    report['n_containing_unblocked_5'] = sum(1 for r in recs if r['contains_unblocked_5_subset'])
    report['n_not_containing'] = sum(1 for r in recs if not r['contains_unblocked_5_subset'])
    ex = [r for r in recs if r['alice'] == [0, 10, 11, 12, 16, 19]]
    report['example_0_10_11_12_16_19'] = ex[0] if ex else None
    report['records'] = recs
    report['seconds'] = round(time.time() - t0, 2)
    json.dump(report, open(out, 'w'), indent=1)
    summ = {k: v for k, v in report.items() if k != 'records'}
    print(json.dumps(summ, indent=1))


if __name__ == '__main__':
    main(sys.argv[1])
