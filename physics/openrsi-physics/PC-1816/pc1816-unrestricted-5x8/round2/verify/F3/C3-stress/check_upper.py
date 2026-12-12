#!/usr/bin/env python3
"""C3 stress check, part 1 (upper bound and model consistency).

1. Rebuild the Alice configuration exactly (Eisenstein integers) from its name
   and compare with the track's cfg_mubF6.json (same rays, same order).
2. Special lines / planes computed exactly; compare the generator mask set with
   the track's povm_check.Cone masks (track lib imported read-only).
3. The 12 integer-cover columns (int_cover_hex): union = all 729 words?  For each
   column, an EXACT Bob POVM at G = I: rational coefficients c_j >= 0 with
   sum_j c_j u_j u_j^dag/|u_j|^2 = I, every u_j a special line hitting every word
   of the column, or a vector in a^perp for an Alice ray a in every word of it.
   (LP vertex found by HiGHS, then solved and checked in exact rationals.)
4. Complementary slackness with the stored dual (weights k/18): every cover
   column must have weight exactly 1 and every support word must be covered
   exactly once if both bounds are right.
Writes upper.json.
"""
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_model as EM  # noqa: E402

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
TAG = 'mubF6_s5_000-001-002-004-010'


def popcount(x):
    return bin(x).count('1')


def exact_solve(Acols, b):
    """Solve sum_j x_j Acols[j] = b exactly (Fractions); Acols independent.
    Returns x or None if inconsistent."""
    n = len(Acols)
    m = len(b)
    M = [[Acols[j][i] for j in range(n)] + [b[i]] for i in range(m)]
    piv = []
    r = 0
    for c in range(n):
        p = None
        for i in range(r, m):
            if M[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [vi - f * vr for vi, vr in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    for i in range(r, m):
        if M[i][n] != 0:
            return None
    x = [Fr(0)] * n
    for i, c in enumerate(piv):
        x[c] = M[i][n]
    return x


def main():
    out = {}
    bases = EM.build_config()
    Mo = EM.Model(bases)
    # ---- 1. compare with the track's configuration file
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_mubF6.json')))}
    spec = cfgs[EM.NAME]['alice']
    ok = len(spec) == Mo.m
    maxdev = 0.0
    for x in range(Mo.m):
        for o in range(3):
            v = np.array([complex(*z) for z in spec[x][o]])
            u = EM.vc(bases[x][o])
            u = u / np.linalg.norm(u)
            v = v / np.linalg.norm(v)
            maxdev = max(maxdev, 1 - abs(np.vdot(u, v)))
    out['config_matches_track_file'] = bool(ok and maxdev < 1e-12)
    out['config_max_ray_deviation'] = maxdev
    out['rays_pairwise_distinct'] = Mo.distinct
    out['n_lines'] = len(Mo.lines)
    out['n_planes'] = len(Mo.plane_mask)
    out['line_incidence_hist'] = {}
    for inc in Mo.line_inc:
        k = str(len(inc))
        out['line_incidence_hist'][k] = out['line_incidence_hist'].get(k, 0) + 1
    # ---- 2. compare generator masks with the track's Cone
    sys.path.insert(0, os.path.join(FAM, 'lib'))
    import fam_common as FC  # noqa: E402
    import run_eval as RE  # noqa: E402
    import povm_check as PC  # noqa: E402
    al = FC.distinct_bases(RE.to_alice(spec))
    C = FC.Config(al)
    assert C.words == Mo.words
    cone = PC.Cone(C, None)
    track_masks = sorted(cone.masks)
    mine = sorted(Mo.line_mask + Mo.plane_mask)
    out['track_n_lines'] = cone.nl
    out['generator_masks_equal_track'] = (track_masks == mine)
    out['line_masks_equal_track'] = sorted(cone.masks[:cone.nl]) == sorted(Mo.line_mask)
    # ---- 3. integer cover
    res = json.load(open(os.path.join(FAM, 'data', 't1cg_%s.json' % TAG)))
    cover = [int(h, 16) for h in res['int_cover_hex']]
    ALL = (1 << Mo.nw) - 1
    uni = 0
    for c in cover:
        uni |= c
    out['cover_size'] = len(cover)
    out['cover_sizes'] = [popcount(c) for c in cover]
    out['cover_union_is_all_729'] = (uni == ALL)
    # also: every column is closed (= intersection of the generators containing it)
    from scipy.optimize import linprog
    cols_report = []
    all_exact = True
    for ci, col in enumerate(cover):
        L, P = Mo.gens_containing(col)
        clo = ALL
        for i in L:
            clo &= Mo.line_mask[i]
        for i in P:
            clo &= Mo.plane_mask[i]
        vecs = [Mo.lines[i] for i in L]
        kinds = [('line', i) for i in L]
        for i in P:
            b, c = Mo.plane_basis[i]
            for lam in [EM.ONE, (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]:
                u = tuple(EM.eadd(b[k], EM.emul(lam, c[k])) for k in range(3))
                vecs.append(u)
                kinds.append(('plane', i))
        A = [EM.herm9_outer(u) for u in vecs]
        Af = np.array([[float(a) for a in col_] for col_ in A]).T
        bf = np.array([float(x) for x in EM.IDENT9])
        rng = np.random.default_rng(ci)
        lp = linprog(rng.random(len(vecs)), A_eq=Af, b_eq=bf, bounds=(0, None), method='highs-ds')
        rec = {'col': ci, 'size': popcount(col), 'closed': clo == col, 'lines_containing': len(L),
               'planes_containing': len(P), 'lp_status': int(lp.status)}
        if lp.status == 0:
            S = [j for j in range(len(vecs)) if lp.x[j] > 1e-9]
            x = exact_solve([A[j] for j in S], EM.IDENT9)
            good = x is not None and all(v >= 0 for v in x)
            if good:
                # exact recheck of the identity
                acc = [Fr(0)] * 9
                for v, j in zip(x, S):
                    for t in range(9):
                        acc[t] += v * A[j][t]
                good = acc == EM.IDENT9
            # exact recheck of exclusion: every element annihilates a ray of every word of the column
            excl_ok = True
            for v, j in zip(x or [], S):
                if v == 0:
                    continue
                u = vecs[j]
                hm = 0
                for s, a in enumerate(Mo.rays):
                    if EM.eiszero(EM.vdot(a, u)):
                        xx, oo = Mo.slot[s]
                        hm |= Mo.fix[xx][oo]
                if hm & col != col:
                    excl_ok = False
            rec.update({'exact_povm': bool(good and excl_ok), 'n_outcomes': sum(1 for v in (x or []) if v != 0),
                        'coeffs': [str(v) for v in (x or []) if v != 0],
                        'outcome_vectors': [[[int(z[0]), int(z[1])] for z in vecs[j]] for v, j in zip(x or [], S) if v != 0],
                        'outcome_kinds': [kinds[j][0] for v, j in zip(x or [], S) if v != 0]})
            all_exact &= bool(good and excl_ok)
        else:
            rec['exact_povm'] = False
            all_exact = False
        cols_report.append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k not in ('coeffs', 'outcome_vectors')}), flush=True)
    out['columns'] = cols_report
    out['all_columns_exact_povm'] = all_exact
    # ---- 4. complementary slackness with the stored dual
    mu = np.array(res['best_mu'])
    k18 = np.round(mu * 18).astype(int)
    out['dual_max_dev_from_k_over_18'] = float(np.max(np.abs(mu * 18 - k18)))
    out['dual_support'] = int((k18 > 0).sum())
    out['dual_sum_times_18'] = int(k18.sum())
    wcol = [int(sum(k18[i] for i in range(Mo.nw) if (c >> i) & 1)) for c in cover]
    out['cover_column_weights_times_18'] = wcol
    mult = [sum(1 for c in cover if (c >> i) & 1) for i in range(Mo.nw)]
    out['support_word_cover_multiplicities'] = sorted(set(mult[i] for i in range(Mo.nw) if k18[i] > 0))
    out['min_cover_multiplicity_all_words'] = min(mult)
    json.dump(out, open(os.path.join(HERE, 'upper.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'columns'}, indent=1))


if __name__ == '__main__':
    main()
