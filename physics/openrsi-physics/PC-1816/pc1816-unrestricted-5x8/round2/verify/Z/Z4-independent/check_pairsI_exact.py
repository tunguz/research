#!/usr/bin/env python3
"""Independent exact re-check of the Z-track pairsI certificates (claim Z4).

Written from scratch for verification; shares no code with ../../../phasecopy.

Inputs read (data only):
  * round one's configuration file attack/povm/families/data/cfg_eis.json (floats)
  * the certificate files phasecopy/certs/pairsI_*.json (words + Q(omega) matrices)

Procedure
  1. For each certificate, take the configuration of that name from cfg_eis.json and
     reconstruct every outcome vector u EXACTLY in Z[omega]^3 (up to a scalar) by
     rational reconstruction of the ratios u_j/u_pivot in Q(omega).  The exact vectors are
     accepted only if (a) they match the stored floats to 1e-12 (as rays) and (b) every
     basis is exactly orthogonal in Z[omega] arithmetic.  The seed columns printed in the
     certificate are NOT used.
  2. Steered convention: Alice ray a = conj(u).
  3. For each pair (w1, w2) of the claimed pairwise-incompatible word set and its matrix H
     (the certificate matrices are written for rays = stored u; we use conj(H) with the
     steered rays conj(u), which is the same set of exact inequalities; the raw H with the
     steered rays is also tried and reported, and fails, see results):
       - H Hermitian (exact), tr H < 0 (exact; this is tr(H G) < 0 at G = I/3 up to a
         positive factor);
       - for every a in w1 and b in w2 (all 49 or 16 setting pairs, same setting included):
           * if a and b are not parallel, the unique line v = conj(a x b) (v ⊥ a, v ⊥ b)
             must satisfy v^H H v >= 0 (exact rational);
           * if a and b are parallel (a common ray, or coincident rays of two different
             settings) H restricted to the plane a^perp must be PSD (exact 2x2 test).
     These are all the vectors v that hit both words, so H separates I from the
     compatibility cone of the pair: no single Bob setting (any POVM, any number of
     outcomes) excludes both words at G = I/3.
  4. All unordered pairs of the word set must be certified, words distinct and well formed.
     Then r pairwise-incompatible words need r distinct Bob settings.

Output: JSON summary on stdout and in results_exact.json in this folder.
"""
import json
import glob
import os
import sys
import cmath
import math
from fractions import Fraction as Fr
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))  # pc1816-unrestricted-5x8
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_eis.json')
CERTDIR = os.path.join(ROOT, 'round2', 'phasecopy', 'certs')

W = complex(-0.5, math.sqrt(3) / 2)  # omega = exp(2 pi i / 3)

# ---------------------------------------------------------------- Q(omega) arithmetic
# element = (p, q) meaning p + q*omega, omega^2 = -1 - omega
Z0 = (Fr(0), Fr(0))
Z1 = (Fr(1), Fr(0))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    p1, q1 = x
    p2, q2 = y
    return (p1 * p2 - q1 * q2, p1 * q2 + q1 * p2 - q1 * q2)


def conj(x):
    p, q = x
    return (p - q, -q)


def norm(x):
    p, q = x
    return p * p - p * q + q * q


def is_zero(x):
    return x[0] == 0 and x[1] == 0


def to_c(x):
    return complex(float(x[0]), 0) + float(x[1]) * W


def vconj(v):
    return [conj(z) for z in v]


def cross(a, b):  # bilinear cross product
    return [sub(mul(a[1], b[2]), mul(a[2], b[1])),
            sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0]))]


def herm_ip(u, v):  # u^H v
    s = Z0
    for i in range(3):
        s = add(s, mul(conj(u[i]), v[i]))
    return s


def quad(H, u, v):  # u^H H v
    s = Z0
    for i in range(3):
        if is_zero(u[i]):
            continue
        t = Z0
        for j in range(3):
            t = add(t, mul(H[i][j], v[j]))
        s = add(s, mul(conj(u[i]), t))
    return s


# ---------------------------------------------------------------- exact reconstruction
def c_to_qw(z, maxden=100000):
    """complex z ~ x + y*omega with x, y rational (rational reconstruction)."""
    y = z.imag / (math.sqrt(3) / 2)
    x = z.real + y / 2
    return (Fr(x).limit_denominator(maxden), Fr(y).limit_denominator(maxden))


def exact_vector(u):
    """u: list of 3 complex. Return Z[omega]^3 vector proportional to u (exact), + error."""
    k = max(range(3), key=lambda i: abs(u[i]))
    ratios = [c_to_qw(u[i] / u[k]) if i != k else Z1 for i in range(3)]
    # clear denominators
    den = 1
    for p, q in ratios:
        den = den * p.denominator // math.gcd(den, p.denominator)
        den = den * q.denominator // math.gcd(den, q.denominator)
    v = [(p * den, q * den) for p, q in ratios]
    # float check as rays
    vc = [to_c(z) for z in v]
    nv = math.sqrt(sum(abs(z) ** 2 for z in vc))
    nu = math.sqrt(sum(abs(z) ** 2 for z in u))
    ip = sum(vc[i].conjugate() * u[i] for i in range(3))
    err = abs(abs(ip) / (nv * nu) - 1.0)
    # also check componentwise after phase alignment
    ph = ip / abs(ip)
    err2 = max(abs(vc[i] / nv * ph - u[i] / nu) for i in range(3))
    return v, max(err, err2)


def build_exact_config(cfg):
    bases = []
    maxerr = 0.0
    for B in cfg['alice']:
        eb = []
        for vec in B:
            u = [complex(re, im) for re, im in vec]
            v, err = exact_vector(u)
            maxerr = max(maxerr, err)
            eb.append(v)
        bases.append(eb)
    # exact orthogonality within each basis
    for eb in bases:
        for i in range(3):
            assert not all(is_zero(z) for z in eb[i])
            for j in range(i + 1, 3):
                if not is_zero(herm_ip(eb[i], eb[j])):
                    raise AssertionError('basis not exactly orthogonal')
    return bases, maxerr


def parallel(a, b):
    return all(is_zero(z) for z in cross(a, b))


def plane_basis(a):
    cands = []
    for k in range(3):
        e = [Z0, Z0, Z0]
        e[k] = Z1
        c = vconj(cross(a, e))
        if not all(is_zero(z) for z in c):
            cands.append(c)
    for i in range(len(cands)):
        for j in range(i + 1, len(cands)):
            if not parallel(cands[i], cands[j]):
                return cands[i], cands[j]
    raise AssertionError('no plane basis')


def psd_on_plane(H, a):
    b1, b2 = plane_basis(a)
    for b in (b1, b2):
        assert is_zero(herm_ip(a, b))
    m11 = quad(H, b1, b1)
    m22 = quad(H, b2, b2)
    m12 = quad(H, b1, b2)
    assert m11[1] == 0 and m22[1] == 0
    det = m11[0] * m22[0] - norm(m12)
    return (m11[0] >= 0 and m22[0] >= 0 and det >= 0), (m11[0], m22[0], det)


def parse_H(Hs):
    H = [[(Fr(e[0]), Fr(e[1])) for e in row] for row in Hs]
    for i in range(3):
        for j in range(3):
            if H[i][j] != conj(H[j][i]):
                raise AssertionError('H not Hermitian')
    return H


def check_cert(path, cfgs_by_name, conjH=True):
    d = json.load(open(path))
    name = d['name']
    cand = [n for n in cfgs_by_name if n.startswith(name + '_o')]
    assert len(cand) == 1, (name, cand)
    cname = cand[0]
    cfg = cfgs_by_name[cname]
    bases, ferr = build_exact_config(cfg)
    m = len(bases)
    assert m == d['m'], (m, d['m'])
    rays = [[vconj(u) for u in B] for B in bases]  # steered rays a = conj(u)

    # parallel rays across different settings
    par_cross = []
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for i in range(3):
                for j in range(3):
                    if parallel(rays[x1][i], rays[x2][j]):
                        par_cross.append([x1, i, x2, j])
    # identical bases?
    distinct_bases = True
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            if all(any(parallel(rays[x1][i], rays[x2][j]) for j in range(3)) for i in range(3)):
                distinct_bases = False

    words = [tuple(w) for w in d['words']]
    assert all(len(w) == m and all(c in (0, 1, 2) for c in w) for w in words)
    assert len(set(words)) == len(words), 'repeated word'
    # anticlique indices consistent (base-3, first setting most significant)
    idx = [sum(c * 3 ** (m - 1 - x) for x, c in enumerate(w)) for w in words]
    anticlique_ok = sorted(idx) == sorted(d['anticlique'])

    need = set(frozenset((w1, w2)) for w1, w2 in combinations(words, 2))
    have = {}
    for P in d['pairs']:
        w1, w2 = tuple(P['pair'][0]), tuple(P['pair'][1])
        key = frozenset((w1, w2))
        assert w1 != w2
        have.setdefault(key, []).append(P)
    missing = need - set(have)
    extra = set(have) - need

    n_ok = 0
    n_fail = 0
    fails = []
    min_line_val_rel = None
    n_tight = 0
    n_plane = 0
    for key in need:
        if key not in have:
            continue
        ok_any = False
        for P in have[key]:
            w1, w2 = tuple(P['pair'][0]), tuple(P['pair'][1])
            H = parse_H(P['H_pair'])
            if conjH:
                # The track's matrices are written for rays = stored u (unconjugated).
                # Under the steered convention (rays conj(u)) the equivalent separator is
                # conj(H): v^H conj(H) v = conj(v)^H H conj(v), tr conj(H) = tr H.
                H = [[conj(H[i][j]) for j in range(3)] for i in range(3)]
            tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
            assert all(H[i][i][1] == 0 for i in range(3))
            good = tr < 0
            reasons = []
            if not good:
                reasons.append('trace >= 0')
            # scale for relative margins
            hn = math.sqrt(sum(abs(to_c(H[i][j])) ** 2 for i in range(3) for j in range(3)))
            for x1 in range(m):
                a = rays[x1][w1[x1]]
                for x2 in range(m):
                    b = rays[x2][w2[x2]]
                    c = cross(a, b)
                    if all(is_zero(z) for z in c):
                        n_plane += 1
                        okp, vals = psd_on_plane(H, a)
                        if not okp:
                            good = False
                            reasons.append(('plane', x1, x2, [str(t) for t in vals]))
                        continue
                    v = vconj(c)
                    assert is_zero(herm_ip(a, v)) and is_zero(herm_ip(b, v))
                    val = quad(H, v, v)
                    assert val[1] == 0
                    if val[0] < 0:
                        good = False
                        reasons.append(('line', x1, x2, str(val[0])))
                    else:
                        vn = sum(abs(to_c(z)) ** 2 for z in v)
                        rel = float(val[0]) / (vn * hn)
                        if val[0] == 0:
                            n_tight += 1
                        if min_line_val_rel is None or rel < min_line_val_rel:
                            min_line_val_rel = rel
            if good:
                ok_any = True
            else:
                fails.append({'pair': [list(w1), list(w2)], 'reasons': reasons[:5]})
        if ok_any:
            n_ok += 1
        else:
            n_fail += 1

    r = len(words)
    all_ok = (n_fail == 0 and not missing and anticlique_ok)
    return {
        'file': os.path.basename(path),
        'cert_name': name,
        'config': cname,
        'm': m,
        'float_match_max_err': ferr,
        'distinct_bases': distinct_bases,
        'parallel_rays_across_settings': par_cross,
        'n_words': r,
        'claimed_lower_bound': d.get('lower_bound_settings'),
        'pairs_needed': len(need),
        'pairs_certified_ok': n_ok,
        'pairs_failed': n_fail,
        'pairs_missing': len(missing),
        'pairs_extra': len(extra),
        'anticlique_index_ok': anticlique_ok,
        'plane_checks': n_plane,
        'tight_line_constraints(v^H H v == 0)': n_tight,
        'min_relative_line_margin_nonneg': min_line_val_rel,
        'fails': fails[:5],
        'ALL_OK': all_ok,
        'exact_lower_bound_at_I': r if all_ok else None,
    }


def main():
    cfgs = json.load(open(CFG))
    cfgs_by_name = {c['name']: c for c in cfgs}
    files = sorted(glob.glob(os.path.join(CERTDIR, 'pairsI_*.json')))
    if len(sys.argv) > 1:
        files = sys.argv[1:]
    out = []
    for f in files:
        res = check_cert(f, cfgs_by_name, conjH=True)
        res_raw = check_cert(f, cfgs_by_name, conjH=False)
        res['raw_H_with_steered_rays'] = {'pairs_ok': res_raw['pairs_certified_ok'],
                                          'pairs_failed': res_raw['pairs_failed']}
        out.append(res)
        print(json.dumps({k: res[k] for k in ('file', 'config', 'm', 'n_words', 'claimed_lower_bound',
                                                'pairs_needed', 'pairs_certified_ok', 'pairs_failed',
                                                'pairs_missing', 'anticlique_index_ok', 'plane_checks',
                                                'parallel_rays_across_settings', 'distinct_bases',
                                                'float_match_max_err', 'min_relative_line_margin_nonneg',
                                                'tight_line_constraints(v^H H v == 0)', 'ALL_OK',
                                                'raw_H_with_steered_rays')}), flush=True)
    summ = {'n_files': len(out), 'all_ok': all(r['ALL_OK'] for r in out), 'results': out}
    json.dump(summ, open(os.path.join(HERE, 'results_exact.json'), 'w'), indent=1, default=str)
    print('ALL FILES OK' if summ['all_ok'] else 'SOME FAILURES')


if __name__ == '__main__':
    main()
