#!/usr/bin/env python3
"""Independent re-check of claim C2 (sign-orbit triangle lemma, 139/224 real seeds).

Written from scratch; only the seed files of track C3 are read (as data).

Part A  seed integrity: integer M with M M^T = n^2 I, 'matrix' == M/n,
        distinctness under signed row/column permutations (own canonical form).
Part B  polygon P(O) = {x>=0, sum x = 1 : |o_k| x_k <= |o_i| x_i + |o_j| x_j,
        all columns o, all k} decided EXACTLY by Fourier-Motzkin elimination with
        Fractions (a different algorithm from the track's vertex enumeration).
        Empty  -> Farkas certificate y>=0 (over the 9 triangle rows + 3 sign rows)
                  with y^T A = c (1,1,1), c>0 (re-verified separately).
        Nonempty -> exact rational witness x (re-verified separately).
        Done for columns (the configuration convention: rays = columns of D_s M)
        and, for reference only, for rows.
Part C  per-index comparison with the track's data/tri_cover_real120.json.
Part D  exact instance checks of the lemma: for each empty-polygon seed and a set
        of rational PSD G (dense, diagonal, rank-deficient, identity) build a
        rational diagonal H as in the lemma and verify EXACTLY that
        H is PSD on e_k^perp and on (D_s o)^perp for all four sign copies and
        tr(G H) < 0  (=> word (e_k; D_s o) not excludable at G).
"""
import itertools
import json
import os
import random
import sys
from fractions import Fraction as F

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUT = os.path.dirname(os.path.abspath(__file__))
SIGN4 = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]


# ------------------------------------------------------------------ Part A
def canon_signed(M):
    """Lexicographically minimal matrix over signed row perms x signed col perms."""
    M = np.asarray(M, dtype=np.int64)
    best = None
    for p in itertools.permutations(range(3)):
        for q in itertools.permutations(range(3)):
            A = M[np.ix_(p, q)]
            for rs in itertools.product((1, -1), repeat=3):
                B = (np.array(rs)[:, None] * A)
                for cs in itertools.product((1, -1), repeat=3):
                    C = B * np.array(cs)[None, :]
                    key = tuple(C.ravel().tolist())
                    if best is None or key < best:
                        best = key
    return best


def canon_abs(M):
    A = np.abs(np.asarray(M, dtype=np.int64))
    return min(tuple(A[np.ix_(p, q)].ravel().tolist())
               for p in itertools.permutations(range(3)) for q in itertools.permutations(range(3)))


# ------------------------------------------------------------------ Part B
def rows_of(absO, use_columns=True):
    """12 rows A_r with constraint A_r . x <= 0."""
    vecs = [[absO[l][j] for l in range(3)] for j in range(3)] if use_columns else \
           [[absO[j][l] for l in range(3)] for j in range(3)]
    rows = []
    for o in vecs:
        for k in range(3):
            a = [-F(o[l]) for l in range(3)]
            a[k] = F(o[k])
            rows.append(a)
    for l in range(3):
        a = [F(0)] * 3
        a[l] = F(-1)
        rows.append(a)
    return rows


def fm_decide(rows):
    """Fourier-Motzkin on {A x <= 0, x1+x2+x3 = 1} after x3 = 1-x1-x2.
    Returns ('empty', y) or ('nonempty', x)."""
    R = len(rows)
    cons = []   # (c1, c2, d, y)  meaning c1 x1 + c2 x2 <= d,  y = multipliers
    for r, a in enumerate(rows):
        y = [F(0)] * R
        y[r] = F(1)
        cons.append((a[0] - a[2], a[1] - a[2], -a[2], y))

    def elim(cs, idx):
        P = [c for c in cs if c[idx] > 0]
        N = [c for c in cs if c[idx] < 0]
        Z = [c for c in cs if c[idx] == 0]
        out = list(Z)
        for p in P:
            for q in N:
                lam, mu = -q[idx], p[idx]
                c1 = lam * p[0] + mu * q[0]
                c2 = lam * p[1] + mu * q[1]
                d = lam * p[2] + mu * q[2]
                y = [lam * u + mu * v for u, v in zip(p[3], q[3])]
                out.append((c1, c2, d, y))
        return out

    c_x1 = elim(cons, 1)          # constraints in x1 only (c2 == 0)
    c_0 = elim(c_x1, 0)           # constraints 0 <= d
    bad = [c for c in c_0 if c[0] == 0 and c[1] == 0 and c[2] < 0]
    if bad:
        y = bad[0][3]
        # normalise so that y^T A = (1,1,1)
        cval = sum(yy * rows[r][0] for r, yy in enumerate(y))
        y = [yy / cval for yy in y]
        return 'empty', y
    # feasible: back-substitute
    lo = max([c[2] / c[0] for c in c_x1 if c[0] < 0], default=None)
    hi = min([c[2] / c[0] for c in c_x1 if c[0] > 0], default=None)
    lo = F(0) if lo is None else lo
    hi = F(1) if hi is None else hi
    assert lo <= hi
    x1 = (lo + hi) / 2
    lo2 = max([(c[2] - c[0] * x1) / c[1] for c in cons if c[1] < 0], default=F(0))
    hi2 = min([(c[2] - c[0] * x1) / c[1] for c in cons if c[1] > 0], default=F(1))
    assert lo2 <= hi2
    x2 = (lo2 + hi2) / 2
    return 'nonempty', [x1, x2, 1 - x1 - x2]


def verify_empty_cert(rows, y):
    if any(v < 0 for v in y):
        return False
    s = [sum(y[r] * rows[r][c] for r in range(len(rows))) for c in range(3)]
    return s[0] == s[1] == s[2] and s[0] > 0


def verify_witness(rows, x):
    if sum(x) != 1:
        return False
    return all(sum(a * xx for a, xx in zip(row, x)) <= 0 for row in rows)


# ------------------------------------------------------------------ Part D
def perp_basis(a):
    a = [F(v) for v in a]
    if a[0] != 0 or a[1] != 0:
        u = [-a[1], a[0], F(0)]
    else:
        u = [F(1), F(0), F(0)]
    w = [a[1] * u[2] - a[2] * u[1], a[2] * u[0] - a[0] * u[2], a[0] * u[1] - a[1] * u[0]]
    return u, w


def psd_on_perp(h, a):
    u, w = perp_basis(a)
    q11 = sum(h[l] * u[l] * u[l] for l in range(3))
    q22 = sum(h[l] * w[l] * w[l] for l in range(3))
    q12 = sum(h[l] * u[l] * w[l] for l in range(3))
    return q11 >= 0 and q22 >= 0 and q11 * q22 - q12 * q12 >= 0


def lemma_H(o_abs2, k, g):
    """Rational h (h_k=-1) with sum_{l!=k} c_l/h_l <= c_k, near-optimal for tr(GH).
    o_abs2 = exact squares |o_l|^2 (Fractions), g = exact diag(G) (Fractions)."""
    others = [l for l in range(3) if l != k]
    C = o_abs2[k]
    S = sum(np.sqrt(float(g[m]) * float(o_abs2[m])) for m in others)
    h = [None] * 3
    h[k] = F(-1)
    for l in others:
        if o_abs2[l] == 0:
            h[l] = F(1, 10 ** 12)
        elif g[l] == 0:
            h[l] = F(10 ** 9)
        else:
            val = np.sqrt(float(o_abs2[l]) / float(g[l])) * S / float(C)
            h[l] = F(val * (1 + 1e-9)).limit_denominator(10 ** 15)
    for _ in range(60):
        if sum(o_abs2[l] / h[l] for l in others) <= C:
            break
        for l in others:
            h[l] *= F(1000001, 1000000)
    return h


def rand_G(rng, kind):
    if kind == 'identity':
        return [[F(int(i == j)) for j in range(3)] for i in range(3)]
    if kind == 'diag':
        d = [F(rng.randint(1, 50)) for _ in range(3)]
        return [[d[i] if i == j else F(0) for j in range(3)] for i in range(3)]
    if kind == 'diag_rank2':
        d = [F(rng.randint(1, 50)) for _ in range(3)]
        d[rng.randrange(3)] = F(0)
        return [[d[i] if i == j else F(0) for j in range(3)] for i in range(3)]
    if kind == 'diag_skew':     # strongly unequal Schmidt weights
        d = [F(rng.choice([1, 2, 3, 400, 900, 2500])) for _ in range(3)]
        return [[d[i] if i == j else F(0) for j in range(3)] for i in range(3)]
    # dense: R R^T with complex-free integer R (real symmetric PSD); dense Hermitian
    # G only enters tr(GH) through its diagonal since H is diagonal.
    R = [[rng.randint(-6, 6) for _ in range(3)] for _ in range(3)]
    return [[F(sum(R[i][m] * R[j][m] for m in range(3))) for j in range(3)] for i in range(3)]


def lemma_instance_checks(M, rng, n_dense=6):
    """Return list of per-G records; every record must have certified=True."""
    Mi = [[int(v) for v in row] for row in M]
    o_cols = [[Mi[l][j] for l in range(3)] for j in range(3)]
    kinds = ['identity'] + ['diag'] * 3 + ['diag_rank2'] * 2 + ['diag_skew'] * 3 + ['dense'] * n_dense
    recs = []
    for kind in kinds:
        G = rand_G(rng, kind)
        g = [G[l][l] for l in range(3)]
        if all(v == 0 for v in g):
            continue
        sg = [np.sqrt(float(v)) for v in g]
        best = None
        for j, o in enumerate(o_cols):
            for k in range(3):
                i1, i2 = [l for l in range(3) if l != k]
                viol = abs(o[k]) * sg[k] - abs(o[i1]) * sg[i1] - abs(o[i2]) * sg[i2]
                if best is None or viol > best[0]:
                    best = (viol, j, k)
        viol, j, k = best
        rec = {'kind': kind, 'g': [str(v) for v in g], 'col': j, 'k': k, 'float_violation': float(viol)}
        if viol <= 0:
            rec['certified'] = False
            rec['note'] = 'no violated triangle (contradicts empty polygon)'
            recs.append(rec)
            continue
        o = o_cols[j]
        o_abs2 = [F(o[l] * o[l]) for l in range(3)]
        h = lemma_H(o_abs2, k, g)
        ok_ek = all(h[l] >= 0 for l in range(3) if l != k)
        word = [[1 if l == k else 0 for l in range(3)]] + [[s[l] * o[l] for l in range(3)] for s in SIGN4]
        ok_perps = all(psd_on_perp(h, a) for a in word[1:])
        tr = sum(G[l][l] * h[l] for l in range(3))
        rec.update({'h': [str(v) for v in h], 'psd_on_ek_perp': ok_ek, 'psd_on_all_copy_perps': ok_perps,
                    'trGH': float(tr), 'certified': bool(ok_ek and ok_perps and tr < 0)})
        recs.append(rec)
    return recs


def main():
    seeds = json.load(open(os.path.join(FAM, 'data', 'seeds_real120.json')))
    track = json.load(open(os.path.join(FAM, 'data', 'tri_cover_real120.json')))
    rng = random.Random(20261206)
    out = {'n_seeds': len(seeds), 'per_seed': []}
    canon_seen = {}
    dup = []
    n_empty_cols = n_empty_rows = 0
    mismatches = []
    integrity_fail = []
    lemma_fail = []
    n_lemma_checks = 0
    for idx, s in enumerate(seeds):
        M = s['int_matrix']
        n = s['n']
        Mn = np.array(M, dtype=np.int64)
        ok_orth = (Mn @ Mn.T == n * n * np.eye(3, dtype=np.int64)).all()
        mat = np.array([[complex(*z) for z in row] for row in s['matrix']])
        ok_mat = np.allclose(mat, Mn / n, atol=1e-12)
        if not (ok_orth and ok_mat and s.get('family') == 'real'):
            integrity_fail.append(idx)
        key = canon_signed(M)
        if key in canon_seen:
            dup.append((canon_seen[key], idx))
        else:
            canon_seen[key] = idx
        absO = [[abs(int(v)) for v in row] for row in M]
        res = {}
        for label, usecol in (('cols', True), ('rows', False)):
            rows = rows_of(absO, usecol)
            status, cert = fm_decide(rows)
            if status == 'empty':
                good = verify_empty_cert(rows, cert)
            else:
                good = verify_witness(rows, cert)
            res[label] = {'status': status, 'cert_verified': bool(good), 'cert': [str(v) for v in cert]}
        if res['cols']['status'] == 'empty':
            n_empty_cols += 1
        if res['rows']['status'] == 'empty':
            n_empty_rows += 1
        tr = track[idx]
        assert tr['index'] == idx and tr['int_matrix'] == M
        if tr['region_empty'] != (res['cols']['status'] == 'empty'):
            mismatches.append(idx)
        rec = {'index': idx, 'n': n, 'int_matrix': M, 'orthogonal': bool(ok_orth), 'matrix_matches': bool(ok_mat),
               'abs_key': list(canon_abs(M)), 'polygon_cols': res['cols'], 'polygon_rows': res['rows'],
               'track_region_empty': tr['region_empty']}
        if res['cols']['status'] == 'empty':
            recs = lemma_instance_checks(M, rng)
            n_lemma_checks += len(recs)
            if not all(r['certified'] for r in recs):
                lemma_fail.append(idx)
            rec['lemma_instances'] = recs
        out['per_seed'].append(rec)
        if idx % 40 == 0:
            print('done', idx, flush=True)
    out['summary'] = {
        'integrity_fail_indices': integrity_fail,
        'duplicate_pairs_under_signed_perms': dup,
        'n_distinct_classes': len(canon_seen),
        'n_distinct_abs_patterns': len({tuple(r['abs_key']) for r in out['per_seed']}),
        'n_empty_columns_exact_FM': n_empty_cols,
        'n_empty_rows_exact_FM_reference_only': n_empty_rows,
        'all_certificates_verified': all(r['polygon_cols']['cert_verified'] and r['polygon_rows']['cert_verified']
                                         for r in out['per_seed']),
        'mismatch_vs_track_tri_cover_real120': mismatches,
        'n_lemma_instance_checks': n_lemma_checks,
        'lemma_instance_failures': lemma_fail,
        'real_analogue_index0_center_in_P': None,
    }
    # (1,1,1)/3 in P for index 0 (real analogue) and for F (all |o_l| equal)
    rows0 = rows_of([[abs(int(v)) for v in row] for row in seeds[0]['int_matrix']], True)
    out['summary']['real_analogue_index0_center_in_P'] = verify_witness(rows0, [F(1, 3)] * 3)
    rowsF = rows_of([[1] * 3 for _ in range(3)], True)
    out['summary']['fourier_center_in_P'] = verify_witness(rowsF, [F(1, 3)] * 3)
    json.dump(out, open(os.path.join(OUT, 'c2_exact_results.json'), 'w'), indent=1)
    print(json.dumps(out['summary'], indent=1))


if __name__ == '__main__':
    main()
