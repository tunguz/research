#!/usr/bin/env python3
"""Independent exact re-check of the track-Z pointsG certificates (claim Z5).

Written from scratch for the adversarial verification; shares no code with the
track's scripts (it only reads their JSON files as data).

Arithmetic: elements of Q(omega) are kept as pairs (p, q) = p + q*omega,
omega^2 = -1 - omega (the track's verifier works in Q(sqrt(-3)) instead).
Every matrix is scaled by a positive integer to clear denominators, so all
sign tests are done with Python integers.

Checks per certified point:
  * G Hermitian, trace exactly 1, PSD via the characteristic-polynomial test
    (e1 = tr G >= 0, e2 = sum of principal 2x2 minors >= 0, e3 = det G >= 0;
    for a Hermitian matrix this is equivalent to all eigenvalues >= 0);
  * the words are distinct, valid (one outcome in {0,1,2} per Alice basis);
  * for every unordered pair of words there is a separator H (Hermitian) with
      - v^dag H v >= 0 for every line v = conj(a x b), a ray of w1, b ray of w2,
        a, b distinct rays,
      - the compression E^dag H E >= 0 (E a 3x2 basis of a^perp built from
        cross products) for every ray a common to w1 and w2,
      - no extra word matrices (pure pointwise certificate),
      - tr(H G) < 0 (exactly).
    Then G is not in cone{v v^dag} + sum PSD(a^perp), i.e. no single Bob
    setting can exclude both words at G; r pairwise-incompatible words force
    at least r Bob settings at G.
Configuration: rebuilt exactly in Z[omega] from the certificate's seed
columns and generator, then matched (as a set of bases, each a set of rays)
against the stored float configuration in attack/povm/families/data/cfg_eis.json
and against the float seed in seeds_eis21.json.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CFG = os.path.join(ROOT, 'attack/povm/families/data/cfg_eis.json')
SEEDS = os.path.join(ROOT, 'attack/povm/families/data/seeds_eis21.json')

# ---------------- Z[omega] integer arithmetic: x = (p, q) = p + q w -----------


def zmul(x, y):
    p1, q1 = x
    p2, q2 = y
    # (p1 + q1 w)(p2 + q2 w) = p1p2 + (p1q2 + q1p2) w + q1q2 w^2, w^2 = -1 - w
    return (p1 * p2 - q1 * q2, p1 * q2 + q1 * p2 - q1 * q2)


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zconj(x):
    # conj(w) = w^2 = -1 - w  ->  conj(p + q w) = (p - q) - q w
    return (x[0] - x[1], -x[1])


def zscale(c, x):
    return (c * x[0], c * x[1])


ZERO = (0, 0)
ONE = (1, 0)


def zcomplex(x):
    w = complex(-0.5, math.sqrt(3) / 2)
    return x[0] + x[1] * w


def vcross(a, b):
    return [zsub(zmul(a[1], b[2]), zmul(a[2], b[1])),
            zsub(zmul(a[2], b[0]), zmul(a[0], b[2])),
            zsub(zmul(a[0], b[1]), zmul(a[1], b[0]))]


def vconj(a):
    return [zconj(t) for t in a]


def iszero(v):
    return all(t == ZERO for t in v)


def herm_ip(x, y):
    """x^dag y."""
    s = ZERO
    for a, b in zip(x, y):
        s = zadd(s, zmul(zconj(a), b))
    return s


def qform(H, x, y):
    """x^dag H y for integer Z[omega] matrix H."""
    s = ZERO
    for i in range(3):
        cxi = zconj(x[i])
        if cxi == ZERO:
            continue
        t = ZERO
        for j in range(3):
            if y[j] != ZERO:
                t = zadd(t, zmul(H[i][j], y[j]))
        s = zadd(s, zmul(cxi, t))
    return s


# ---------------- exact rational parsing and scaling ---------------------------


def parse_matrix(M):
    """3x3 matrix of [p, q] strings -> list of (Fr p, Fr q)."""
    return [[(Fr(e[0]), Fr(e[1])) for e in row] for row in M]


def to_int_matrix(Mf):
    """Scale by the positive lcm of denominators -> integer pairs, scale."""
    L = 1
    for row in Mf:
        for p, q in row:
            L = L * p.denominator // math.gcd(L, p.denominator)
            L = L * q.denominator // math.gcd(L, q.denominator)
    Mi = [[(int(p * L), int(q * L)) for (p, q) in row] for row in Mf]
    return Mi, L


def is_hermitian(Mi):
    return all(Mi[i][j] == zconj(Mi[j][i]) for i in range(3) for j in range(3))


def real_of(x):
    """value of a real element of Z[omega] (asserts it is real)."""
    if x[1] != 0:
        raise ValueError('not real: %r' % (x,))
    return x[0]


def charpoly_psd(Gi):
    """Hermitian integer matrix: PSD iff e1, e2, e3 >= 0 (Descartes, real roots)."""
    e1 = real_of(zadd(zadd(Gi[0][0], Gi[1][1]), Gi[2][2]))
    e2 = 0
    for i, j in combinations(range(3), 2):
        e2 += real_of(zsub(zmul(Gi[i][i], Gi[j][j]), zmul(Gi[i][j], Gi[j][i])))
    # det by cofactor expansion
    d = ZERO
    for (i, j, k, s) in [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (1, 0, 2, -1), (2, 1, 0, -1)]:
        t = zmul(zmul(Gi[0][i], Gi[1][j]), Gi[2][k])
        d = zadd(d, t) if s > 0 else zsub(d, t)
    e3 = real_of(d)
    return e1 >= 0 and e2 >= 0 and e3 >= 0, (e1, e2, e3)


def trace_prod(Hi, Gi):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = zadd(s, zmul(Hi[i][j], Gi[j][i]))
    return s


# ---------------- configuration ------------------------------------------------

STD = [[ONE if i == k else ZERO for i in range(3)] for k in range(3)]
# z = exp(i pi / 3) = 1 + omega ; powers z^e for e = 0..5
ZPOW = [ONE]
for _ in range(5):
    ZPOW.append(zmul(ZPOW[-1], (1, 1)))


def same_ray(a, b):
    return iszero(vcross(a, b))


def build_config(cert):
    cols = [[(int(p), int(q)) for (p, q) in c] for c in cert['seed_columns_Zomega']]
    for c in cols:
        for (p, q) in c:
            pass
    a, b = cert['gen']
    elems = sorted({((k * a) % 6, (k * b) % 6) for k in range(6)})
    cand = [STD]
    for e1, e2 in elems:
        d = [ONE, ZPOW[e1], ZPOW[e2]]
        cand.append([[zmul(d[i], c[i]) for i in range(3)] for c in cols])
    bases = []
    for B in cand:
        dup = False
        for C in bases:
            if all(any(same_ray(u, v) for v in C) for u in B):
                dup = True
                break
        if not dup:
            bases.append(B)
    return cols, bases


def check_config(cert, cols, bases, cfg_by_name, seeds):
    """Exactness and identity of the configuration. Returns dict of checks."""
    out = {}
    # orthogonality of seed columns and of every basis
    ok = True
    for B in bases:
        for i in range(3):
            if herm_ip(B[i], B[i]) == ZERO:
                ok = False
            for j in range(i + 1, 3):
                if herm_ip(B[i], B[j]) != ZERO:
                    ok = False
    out['bases_orthogonal_exact'] = ok
    out['m_matches'] = (len(bases) == cert['m'])
    # float seed identification (columns up to phase)
    S = seeds[cert['seed']]['matrix']
    Sf = [[complex(z[0], z[1]) for z in row] for row in S]
    worst = 0.0
    for j, c in enumerate(cols):
        ce = [zcomplex(t) for t in c]
        cf = [Sf[i][j] for i in range(3)]
        ip = abs(sum(x.conjugate() * y for x, y in zip(cf, ce)))
        n1 = math.sqrt(sum(abs(x) ** 2 for x in cf))
        n2 = math.sqrt(sum(abs(x) ** 2 for x in ce))
        worst = max(worst, 1 - ip / (n1 * n2))
    out['seed_column_mismatch'] = worst
    # match against the stored float configuration (set of bases of rays)
    nm = [n for n in cfg_by_name if n.startswith(cert['name'] + '_o')]
    out['cfg_names'] = nm
    if len(nm) != 1:
        out['cfg_match'] = False
        return out
    alice = cfg_by_name[nm[0]]['alice']
    fb = [[[complex(z[0], z[1]) for z in vec] for vec in B] for B in alice]
    eb = [[[zcomplex(t) for t in vec] for vec in B] for B in bases]

    def ovl(u, v):
        ip = abs(sum(x.conjugate() * y for x, y in zip(u, v)))
        return ip / math.sqrt(sum(abs(x) ** 2 for x in u) * sum(abs(x) ** 2 for x in v))

    def basis_eq(B1, B2, conj=False):
        if conj:
            B2 = [[x.conjugate() for x in v] for v in B2]
        return all(any(ovl(u, v) > 1 - 1e-9 for v in B2) for u in B1)

    same_order = (len(fb) == len(eb)) and all(
        all(ovl(eb[x][k], fb[x][k]) > 1 - 1e-9 for k in range(3)) for x in range(len(eb)))
    as_sets = (len(fb) == len(eb)) and all(any(basis_eq(E, Fb) for Fb in fb) for E in eb) and \
        all(any(basis_eq(E, Fb) for E in eb) for Fb in fb)
    as_sets_conj = (len(fb) == len(eb)) and all(any(basis_eq(E, Fb, True) for Fb in fb) for E in eb)
    out['cfg_match_same_order_and_ray_order'] = same_order
    out['cfg_match_as_sets'] = as_sets
    out['cfg_match_as_sets_after_conj'] = as_sets_conj
    out['cfg_match'] = as_sets or as_sets_conj
    return out


# ---------------- certificate checks -------------------------------------------


def perp_basis(a):
    ca = vconj(a)
    vs = [vcross(ca, STD[k]) for k in range(3)]
    for i, j in combinations(range(3), 2):
        if not iszero(vcross(vs[i], vs[j])):
            return vs[i], vs[j]
    raise ValueError('degenerate ray')


def psd_on_perp(Hi, a):
    e1, e2 = perp_basis(a)
    m11 = real_of(qform(Hi, e1, e1))
    m22 = real_of(qform(Hi, e2, e2))
    m12 = qform(Hi, e1, e2)
    det = m11 * m22 - real_of(zmul(m12, zconj(m12)))
    return m11 >= 0 and m22 >= 0 and det >= 0


def check_pair(bases, w1, w2, Hi, Gi):
    """Returns (ok, reason, trHG_scaled)."""
    if not is_hermitian(Hi):
        return False, 'H not Hermitian', None
    R1 = [bases[x][o] for x, o in enumerate(w1)]
    R2 = [bases[x][o] for x, o in enumerate(w2)]
    nlines = 0
    ncommon = 0
    seen_common = []
    for a in R1:
        for b in R2:
            if same_ray(a, b):
                if any(same_ray(a, c) for c in seen_common):
                    continue
                seen_common.append(a)
                ncommon += 1
                if not psd_on_perp(Hi, a):
                    return False, 'not PSD on perp of common ray', None
            else:
                v = vconj(vcross(a, b))
                val = real_of(qform(Hi, v, v))
                nlines += 1
                if val < 0:
                    return False, 'negative on a line', None
    t = real_of(trace_prod(Hi, Gi))
    if not t < 0:
        return False, 'tr(HG) >= 0', t
    return True, 'ok (%d lines, %d common rays)' % (nlines, ncommon), t


def eig_float(Gf):
    import numpy as np
    w = complex(-0.5, math.sqrt(3) / 2)
    M = np.array([[float(p) + float(q) * w for (p, q) in row] for row in Gf])
    return sorted(np.linalg.eigvalsh((M + M.conj().T) / 2).tolist())


def verify_file(path):
    t0 = time.time()
    cert = json.load(open(path))
    cfg = json.load(open(CFG))
    cfg_by_name = {c['name']: c for c in cfg}
    seeds = json.load(open(SEEDS))
    cols, bases = build_config(cert)
    cfgchk = check_config(cert, cols, bases, cfg_by_name, seeds)
    m = len(bases)
    res = {'file': os.path.basename(path), 'name': cert.get('name'), 'tag': cert.get('tag'),
           'kind': cert.get('kind'), 'm': m, 'config_checks': cfgchk, 'points': []}
    third = Fr(1, 3)
    for P in cert['points']:
        lb = P.get('lower_bound_settings')
        rec = {'label': P.get('label'), 'claimed_lb': lb}
        Gf = parse_matrix(P['G'])
        is_I3 = all(Gf[i][j] == ((third, Fr(0)) if i == j else (Fr(0), Fr(0))) for i in range(3) for j in range(3))
        rec['G_is_exactly_I3'] = is_I3
        ev = eig_float(Gf)
        rec['eig'] = ev
        rec['eig_dist_from_third'] = max(abs(e - 1 / 3) for e in ev)
        if lb is None:
            rec['status'] = 'uncertified (no claim)'
            res['points'].append(rec)
            continue
        Gi, Lg = to_int_matrix(Gf)
        ok = True
        why = []
        if not is_hermitian(Gi):
            ok = False
            why.append('G not Hermitian')
        tr = Gf[0][0][0] + Gf[1][1][0] + Gf[2][2][0]
        trq = Gf[0][0][1] + Gf[1][1][1] + Gf[2][2][1]
        if not (tr == 1 and trq == 0):
            ok = False
            why.append('trace != 1')
        psd, ecoef = charpoly_psd(Gi) if ok else (False, None)
        if not psd:
            ok = False
            why.append('G not PSD')
        words = [tuple(w) for w in (P.get('words') or [])]
        if len(set(words)) != len(words):
            ok = False
            why.append('repeated words')
        if any(len(w) != m or any(o not in (0, 1, 2) for o in w) for w in words):
            ok = False
            why.append('invalid word')
        if len(words) != lb:
            ok = False
            why.append('number of words %d != claimed bound %d' % (len(words), lb))
        pairs = {}
        for c in P.get('pairs') or []:
            k = frozenset([tuple(c['pair'][0]), tuple(c['pair'][1])])
            pairs.setdefault(k, []).append(c)
        npairs_ok = 0
        if ok:
            for u, v in combinations(words, 2):
                cs = pairs.get(frozenset([u, v]))
                if not cs:
                    ok = False
                    why.append('missing pair certificate %s %s' % (u, v))
                    break
                c = cs[0]
                if c.get('H') or c.get('words'):
                    ok = False
                    why.append('pair certificate uses word matrices (not pointwise)')
                    break
                Hi, _ = to_int_matrix(parse_matrix(c['H_pair']))
                good, reason, t = check_pair(bases, list(c['pair'][0]), list(c['pair'][1]), Hi, Gi)
                if not good:
                    ok = False
                    why.append('pair %s %s: %s' % (u, v, reason))
                    break
                npairs_ok += 1
        rec['n_words'] = len(words)
        rec['pairs_checked'] = npairs_ok
        rec['verified'] = ok
        rec['certified_bound'] = len(words) if ok else None
        rec['why'] = why
        res['points'].append(rec)
    res['time_s'] = round(time.time() - t0, 1)
    return res


def main(paths, out_json):
    allres = []
    for p in paths:
        r = verify_file(p)
        allres.append(r)
        cert_pts = [x for x in r['points'] if x['claimed_lb'] is not None]
        nver = sum(1 for x in cert_pts if x.get('verified'))
        bounds = [x['certified_bound'] for x in cert_pts if x.get('verified')]
        print('%-32s m=%d cfg_match=%s same_order=%s points=%d claimed=%d verified=%d min=%s time=%.1fs' % (
            r['file'], r['m'], r['config_checks'].get('cfg_match'),
            r['config_checks'].get('cfg_match_same_order_and_ray_order'),
            len(r['points']), len(cert_pts), nver, min(bounds) if bounds else None, r['time_s']), flush=True)
        json.dump(allres, open(out_json, 'w'), indent=1, default=str)
    return allres


if __name__ == '__main__':
    out = sys.argv[1]
    main(sys.argv[2:], out)
