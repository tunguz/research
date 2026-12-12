#!/usr/bin/env python3
"""Independent re-check of the polygon part of claim C2 (sign-orbit triangle lemma).

P(O) = { x >= 0, sum x = 1 : |o_k| x_k <= |o_i| x_i + |o_j| x_j  for all columns o, all k }.

Part A (real seeds, exact, independent of tri_cover.py's vertex enumeration):
  * Sutherland-Hodgman clipping of the simplex by the 9 half-planes, in Fractions;
  * for every seed found empty: an exact Farkas certificate lambda >= 0 (rational) on the
    9 triangle rows with sum_r lambda_r a_r > 0 componentwise.  (Then for every x >= 0,
    x != 0, sum_r lambda_r (a_r . x) > 0, so some row is strictly violated.)
  * for every seed found nonempty: an exact feasible point.
Part D (complex seeds): exact |o_l|^2 = N/k recovered from the floats (checked to be
  integers/k), Farkas certificate rationalized and verified with mpmath interval arithmetic
  (rigorous sqrt enclosures).  Nonempty complex polygons are only checked numerically.

Usage: python verify_c2_polygon.py <families_dir> <out.json>
"""
import json
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def tri_rows(absO):
    rows = []
    for j in range(3):
        o = [absO[l][j] for l in range(3)]
        for k in range(3):
            a = [-o[l] for l in range(3)]
            a[k] = o[k]
            rows.append((j, k, a))
    return rows


def dot(a, x):
    return sum(ai * xi for ai, xi in zip(a, x))


def clip(poly, a):
    """Keep {x : a.x <= 0}.  poly: list of vertices (Fractions) in cyclic order."""
    if not poly:
        return []
    out = []
    n = len(poly)
    for t in range(n):
        P = poly[t]
        Q = poly[(t + 1) % n]
        fP = dot(a, P)
        fQ = dot(a, Q)
        if fP <= 0:
            out.append(P)
        if (fP < 0 < fQ) or (fQ < 0 < fP):
            lam = fP / (fP - fQ)
            out.append(tuple(p + lam * (q - p) for p, q in zip(P, Q)))
    ded = []
    for v in out:
        if not ded or ded[-1] != v:
            ded.append(v)
    if len(ded) > 1 and ded[0] == ded[-1]:
        ded.pop()
    return ded


def polygon(absO):
    F = Fraction
    poly = [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]
    for (_, _, a) in tri_rows(absO):
        poly = clip(poly, [F(v) for v in a])
        if not poly:
            break
    return poly


def farkas_float(absO):
    rows = [np.array(a, dtype=float) for (_, _, a) in tri_rows(absO)]
    R = np.array(rows)            # 9 x 3
    # variables lambda (9), t ; maximize t  s.t.  R^T lambda >= t*1, sum lambda = 1
    nvar = 10
    c = np.zeros(nvar); c[-1] = -1
    A_ub = np.hstack([-R.T, np.ones((3, 1))])
    b_ub = np.zeros(3)
    A_eq = np.hstack([np.ones((1, 9)), np.zeros((1, 1))])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1], bounds=[(0, None)] * 9 + [(None, None)],
                  method='highs')
    return res.x[:9], -res.fun


def exact_farkas(absO):
    lam, t = farkas_float(absO)
    if t <= 1e-12:
        return None, t
    rows = tri_rows(absO)
    for den in (10**3, 10**6, 10**9, 10**12):
        L = [max(Fraction(0), Fraction(float(v)).limit_denominator(den)) for v in lam]
        comb = [sum(L[r] * rows[r][2][l] for r in range(9)) for l in range(3)]
        if all(c > 0 for c in comb):
            return {'lambda': [str(v) for v in L], 'combination': [str(c) for c in comb]}, t
    return 'FAILED', t


def part_A(fam_dir):
    seeds = json.load(open(fam_dir + '/data/seeds_real120.json'))
    claimed = json.load(open(fam_dir + '/data/tri_cover_real120.json'))
    recs = []
    n_empty = 0
    disagreements = []
    for i, s in enumerate(seeds):
        absO = [[abs(int(x)) for x in row] for row in s['int_matrix']]
        poly = polygon(absO)
        empty = len(poly) == 0
        rec = {'index': i, 'n': s['n'], 'empty_by_clipping': empty}
        if empty:
            n_empty += 1
            cert, t = exact_farkas(absO)
            rec['farkas_margin_float'] = t
            rec['farkas_exact'] = cert
            if cert is None or cert == 'FAILED':
                disagreements.append((i, 'empty by clipping but no exact Farkas certificate'))
        else:
            # verify the feasible point exactly
            v = poly[0]
            ok = all(x >= 0 for x in v) and sum(v) == 1 and all(dot(a, v) <= 0 for (_, _, a) in tri_rows(absO))
            rec['feasible_point'] = [str(x) for x in v]
            rec['feasible_point_ok'] = ok
            if not ok:
                disagreements.append((i, 'clipped point infeasible'))
            cert, t = exact_farkas(absO)
            if cert not in (None,) and t > 1e-12:
                disagreements.append((i, 'nonempty by clipping but Farkas LP margin > 0'))
        if claimed[i]['region_empty'] != empty:
            disagreements.append((i, 'claimed %s vs clipping %s' % (claimed[i]['region_empty'], empty)))
        recs.append(rec)
    return {'seeds': len(seeds), 'empty': n_empty, 'claimed_empty': sum(r['region_empty'] for r in claimed),
            'disagreements': disagreements, 'records': recs}


def part_D(fam_dir):
    import mpmath
    from mpmath import iv
    iv.dps = 50
    out = {}
    for fname, cname in [('seeds_eis21.json', 'tri_cover_eis21.json'), ('seeds_gauss26.json', 'tri_cover_gauss26.json')]:
        seeds = json.load(open(fam_dir + '/data/' + fname))
        claimed = json.load(open(fam_dir + '/data/' + cname))
        res = []
        for i, s in enumerate(seeds):
            M = np.array([[complex(*z) for z in row] for row in s['matrix']])
            k = s['k']
            N = np.abs(M) ** 2 * k
            Nint = np.rint(N)
            int_ok = bool(np.max(np.abs(N - Nint)) < 1e-9)
            unit_ok = bool(np.max(np.abs(M.conj().T @ M - np.eye(3))) < 1e-9)
            absO = np.sqrt(Nint / k)
            lam, t = farkas_float(absO.tolist())
            rec = {'index': i, 'k': k, 'N_integer': int_ok, 'unitary': unit_ok, 'farkas_margin_float': t,
                   'claimed_empty': claimed[i]['region_empty']}
            if t > 1e-9 and int_ok:
                # rigorous interval check of a rationalized certificate
                L = [max(Fraction(0), Fraction(float(v)).limit_denominator(10**6)) for v in lam]
                rows_idx = []
                for j in range(3):
                    for kk in range(3):
                        rows_idx.append((j, kk))
                ok = True
                lows = []
                for l in range(3):
                    acc = iv.mpf(0)
                    for r, (j, kk) in enumerate(rows_idx):
                        if L[r] == 0:
                            continue
                        val = iv.sqrt(iv.mpf(int(Nint[l][j])) / k)
                        sgn = 1 if l == kk else -1
                        acc += iv.mpf(L[r].numerator) / L[r].denominator * sgn * val
                    lows.append(float(acc.a))
                    if not acc.a > 0:
                        ok = False
                rec['interval_certificate_ok'] = ok
                rec['interval_lower_bounds'] = lows
                rec['empty_rigorous'] = ok
            else:
                rec['empty_rigorous'] = False
            rec['agrees_with_claim'] = (claimed[i]['region_empty'] == (t > 1e-9))
            res.append(rec)
        out[fname] = {'seeds': len(seeds), 'claimed_empty': sum(r['region_empty'] for r in claimed),
                      'farkas_positive': sum(1 for r in res if r['farkas_margin_float'] > 1e-9),
                      'empty_rigorous': sum(1 for r in res if r['empty_rigorous']),
                      'disagree': [r['index'] for r in res if not r['agrees_with_claim']],
                      'min_positive_margin': min([r['farkas_margin_float'] for r in res if r['farkas_margin_float'] > 1e-9], default=None),
                      'max_nonpositive_margin': max([r['farkas_margin_float'] for r in res if r['farkas_margin_float'] <= 1e-9], default=None),
                      'records': res}
    return out


if __name__ == '__main__':
    fam_dir = sys.argv[1]
    A = part_A(fam_dir)
    print('Part A: seeds', A['seeds'], 'empty by clipping', A['empty'], 'claimed', A['claimed_empty'],
          'disagreements', A['disagreements'])
    fa = [r for r in A['records'] if r['empty_by_clipping']]
    print('  exact Farkas certificates found:', sum(1 for r in fa if isinstance(r.get('farkas_exact'), dict)),
          'min float margin', min(r['farkas_margin_float'] for r in fa))
    D = part_D(fam_dir)
    for k, v in D.items():
        print('Part D:', k, {kk: vv for kk, vv in v.items() if kk != 'records'})
    json.dump({'A': A, 'D': D}, open(sys.argv[2], 'w'), indent=1, default=str)
