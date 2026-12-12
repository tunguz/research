#!/usr/bin/env python3
"""Independent check of claim F1-4 (CEGAR pool has no 6-cover).

Does NOT import fl_common / fam_common / povm_check.  It
  1. rebuilds the seven Alice bases (standard + (1, w^k, z^b w^2k)/sqrt3, z = e^{i pi/3})
     and compares them with the raw cfg_queue1.json entry,
  2. enumerates the full monomial (and anti-monomial) symmetry group acting on
     words, from scratch (every unitary/antiunitary symmetry must fix the standard
     basis, which is the only basis unbiased to all six others, hence is monomial),
  3. loads the base pool from packed bit arrays (pool_big600.npz + cols files,
     size >= min_size), closes it under the group, and reports the counts,
  4. checks an exact rational dual certificate: word weights y >= 0 (read from
     uniform_bound_certificate_data.json) with sum y = 7 and y(T) <= 1 for every
     pool column T.  Then every cover by pool columns has >= 7 members (exact
     integer arithmetic, common denominator 2088).
  5. also reports the max column weight and any column with weight > 1.
Usage: indep_pool_cert.py out.json min_size file1.npz [file2.npz ...]"""
import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
CFG = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
NAME = 'mubF6_s6:000|001|002|003|004|005'
NW = 3 ** 7


def build_bases():
    w = np.exp(2j * np.pi / 3)
    z = np.exp(1j * np.pi / 3)
    B = [[np.eye(3)[k].astype(complex) for k in range(3)]]
    for b in range(6):
        B.append([np.array([1, w ** k, z ** b * w ** (2 * k)]) / np.sqrt(3) for k in range(3)])
    return B


def same_ray(a, c, tol=1e-9):
    return abs(abs(np.vdot(a, c)) - 1) < tol


def check_against_cfg(B):
    cfg = [c for c in json.load(open(CFG)) if c['name'] == NAME][0]
    raw = [[np.array([complex(*x) for x in v]) for v in Bs] for Bs in cfg['alice']]
    ok = len(raw) == 7
    for x in range(7):
        for o in range(3):
            ok = ok and same_ray(raw[x][o], B[x][o], 1e-9)
    return ok


def words():
    return list(itertools.product(range(3), repeat=7))


def symmetry_word_perms(B):
    rays = [(x, o, B[x][o]) for x in range(7) for o in range(3)]
    sixth = [np.exp(2j * np.pi * k / 6) for k in range(6)]
    W = words()
    widx = {wd: i for i, wd in enumerate(W)}
    perms = {}
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for a in range(6):
            for b in range(6):
                U = Pm @ np.diag([1, sixth[a], sixth[b]])
                for cj in (False, True):
                    lab = {}
                    good = True
                    for (x, o, v) in rays:
                        v2 = U @ (np.conj(v) if cj else v)
                        hit = [(x2, o2) for (x2, o2, u) in rays if same_ray(u, v2)]
                        if len(hit) != 1:
                            good = False
                            break
                        lab[(x, o)] = hit[0]
                    if not good:
                        continue
                    xmap = {}
                    for (x, o), (x2, o2) in lab.items():
                        if xmap.setdefault(x, x2) != x2:
                            good = False
                            break
                    if not good or len(set(xmap.values())) != 7:
                        continue
                    wp = np.empty(NW, dtype=np.int64)
                    for i, wd in enumerate(W):
                        w2 = [None] * 7
                        for x, o in enumerate(wd):
                            x2, o2 = lab[(x, o)]
                            w2[x2] = o2
                        wp[i] = widx[tuple(w2)]
                    perms[tuple(wp.tolist())] = wp
    return list(perms.values())


def load_base(files, min_size):
    rows = set()
    for f in files:
        d = np.load(f)
        for r in d['packed']:
            b = np.unpackbits(r)[:NW].astype(bool)
            if b.sum() >= min_size:
                rows.add(np.packbits(b).tobytes())
    return [np.unpackbits(np.frombuffer(k, dtype=np.uint8))[:NW].astype(bool) for k in rows]


def close_under(base, perms):
    out = {}
    for T in base:
        idx = np.nonzero(T)[0]
        for wp in perms:
            T2 = np.zeros(NW, dtype=bool)
            T2[wp[idx]] = True
            k = np.packbits(T2).tobytes()
            if k not in out:
                out[k] = T2
    return out


def load_weights():
    d = json.load(open(os.path.join(LAND, 'uniform_bound_certificate_data.json')))
    y = [Fraction(0)] * NW
    W = words()
    for r in d['weights']:
        i = r['word_index']
        assert tuple(r['word_(std,b0..b5)']) == W[i], 'word index/tuple mismatch'
        y[i] = Fraction(r['weight'])
    return y


def main():
    out, min_size, files = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    rec = {'files': [os.path.basename(f) for f in files], 'min_size': min_size}
    B = build_bases()
    rec['bases_match_cfg'] = bool(check_against_cfg(B))
    perms = symmetry_word_perms(B)
    rec['group_order_on_words'] = len(perms)
    base = load_base(files, min_size)
    rec['base_columns'] = len(base)
    pool = close_under(base, perms)
    rec['pool_closed'] = len(pool)
    keys = sorted(pool.keys())
    M = np.array([pool[k] for k in keys])
    rec['pool_max_size'] = int(M.sum(axis=1).max())
    rec['pool_min_size'] = int(M.sum(axis=1).min())
    rec['uncovered_words'] = int((~M.any(axis=0)).sum())
    # exact certificate
    y = load_weights()
    den = 1
    for v in y:
        den = den * v.denominator // np.gcd(den, v.denominator)
    yi = np.array([int(v * den) for v in y], dtype=np.int64)
    assert all(Fraction(int(yi[i]), den) == y[i] for i in range(NW))
    rec['weights_den'] = int(den)
    rec['weights_total'] = str(Fraction(int(yi.sum()), den))
    rec['weights_nonneg'] = bool((yi >= 0).all())
    # invariance of the weights under the group
    rec['weights_group_invariant'] = bool(all((yi[wp] == yi).all() for wp in perms))
    colw = M.astype(np.int64) @ yi
    rec['max_column_weight'] = str(Fraction(int(colw.max()), den))
    rec['n_columns_weight_gt_1'] = int((colw > den).sum())
    rec['n_columns_weight_eq_1'] = int((colw == den).sum())
    rec['certificate_valid'] = bool(rec['weights_nonneg'] and (colw <= den).all() and Fraction(int(yi.sum()), den) == 7)
    if rec['certificate_valid']:
        rec['conclusion'] = 'exact: every cover of all %d words by pool columns has >= 7 members (sum y = 7, y(T) <= 1)' % NW
    else:
        bad = np.nonzero(colw > den)[0]
        rec['bad_columns'] = [{'size': int(M[j].sum()), 'weight': str(Fraction(int(colw[j]), den))} for j in bad[:50]]
    json.dump(rec, open(out, 'w'), indent=1)
    print(json.dumps(rec, indent=1))


if __name__ == '__main__':
    main()
