#!/usr/bin/env python3
"""Independent exact re-check of track Z pointsG certificates (Z5 audit).

Written from scratch (shares no code with phasecopy/): arithmetic in Q(omega)
as pairs (a, b) = a + b*omega with omega^2 = -1 - omega; PSD on a^perp is
tested with an explicit orthogonal basis {e1, e2} of a^perp (2x2 Gram test),
not with the projector trick of verify_certs.py.

For every point with a certified bound it checks
  * G Hermitian, trace 1, PSD (principal minors);
  * the anticlique words are distinct, valid words of the configuration;
  * every pair has a certificate H (Hermitian) with v^dag H v >= 0 on all
    lines v = conj(a x b) (a in w1, b in w2, a not parallel to b),
    H|a^perp >= 0 for parallel a, b, and tr(H G) < 0.
It also rebuilds the configuration from the certificate's exact seed columns
and compares it (as a set of bases of rays) with the stored float
configuration in attack/povm/families/data/cfg_eis.json.
Writes a JSON summary (argv[1]) with per-point records (distinctness, I/3).
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_eis.json')


def E(p, q=0):
    return (Fr(p), Fr(q))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def cj(x):
    return (x[0] - x[1], -x[1])


def isreal(x):
    return x[1] == 0


ZERO, ONE = E(0), E(1)


def cpx(x):
    w = complex(-0.5, 3 ** 0.5 / 2)
    return float(x[0]) + float(x[1]) * w


def vcross(a, b):
    return [sub(mul(a[1], b[2]), mul(a[2], b[1])), sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0]))]


def iszero(v):
    return all(t == ZERO for t in v)


def herm_form(H, u, v):
    # u^dag H v
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(cj(u[i]), H[i][j]), v[j]))
    return s


def perp_basis(a):
    for k in range(3):
        ek = [ONE if i == k else ZERO for i in range(3)]
        c = vcross(a, ek)
        if not iszero(c):
            e1 = [cj(t) for t in c]
            e2 = [cj(t) for t in vcross(a, e1)]
            return e1, e2
    raise ValueError('zero vector')


def psd_perp(H, a):
    e1, e2 = perp_basis(a)
    m11 = herm_form(H, e1, e1)
    m22 = herm_form(H, e2, e2)
    m12 = herm_form(H, e1, e2)
    m21 = herm_form(H, e2, e1)
    assert isreal(m11) and isreal(m22)
    d = sub(mul(m11, m22), mul(m12, m21))
    assert isreal(d)
    return m11[0] >= 0 and m22[0] >= 0 and d[0] >= 0


def parse(M):
    return [[E(*z) for z in row] for row in M]


def is_herm(M):
    return all(M[i][j] == cj(M[j][i]) for i in range(3) for j in range(3))


def det3(M):
    t1 = mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1])))
    t2 = mul(M[0][1], sub(mul(M[1][0], M[2][2]), mul(M[1][2], M[2][0])))
    t3 = mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0])))
    return add(sub(t1, t2), t3)


def psd3(M):
    for i in range(3):
        if not (isreal(M[i][i]) and M[i][i][0] >= 0):
            return False
    for i, j in itertools.combinations(range(3), 2):
        d = sub(mul(M[i][i], M[j][j]), mul(M[i][j], M[j][i]))
        if not (isreal(d) and d[0] >= 0):
            return False
    d = det3(M)
    return isreal(d) and d[0] >= 0


def trace_prod(H, G):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(H[i][j], G[j][i]))
    return s


ZP = [E(1, 0), E(1, 1), E(0, 1), E(-1, 0), E(-1, -1), E(0, -1)]   # z^k, z = 1 + omega


def build(cert):
    cols = [[E(*t) for t in c] for c in cert['seed_columns_Zomega']]
    a, b = cert['gen']
    elems = sorted({((k * a) % 6, (k * b) % 6) for k in range(6)})
    bases = [[[ONE if i == k else ZERO for i in range(3)] for k in range(3)]]
    for e1, e2 in elems:
        d = [ONE, ZP[e1], ZP[e2]]
        bases.append([[mul(d[i], c[i]) for i in range(3)] for c in cols])
    out = []
    for B in bases:
        dup = any(all(any(iszero(vcross(u, v)) for v in C) for u in B) for C in out)
        if not dup:
            out.append(B)
    for B in out:
        for i in range(3):
            assert not iszero(B[i])
            for j in range(i + 1, 3):
                assert herm_form(None or [[ONE if p == q else ZERO for q in range(3)] for p in range(3)], B[i], B[j]) == ZERO
    return out


def compare_with_cfg(bases, name, cfgs):
    import numpy as np
    cands = [c for c in cfgs if c['name'].startswith(name + '_o')]
    if not cands:
        return 'no cfg entry'
    res = []
    for c in cands:
        al = [[np.array([complex(*z) for z in v]) for v in B] for B in c['alice']]
        al = [[v / np.linalg.norm(v) for v in B] for B in al]
        ex = [[np.array([cpx(t) for t in v]) for v in B] for B in bases]
        ex = [[v / np.linalg.norm(v) for v in B] for B in ex]

        def same(u, v):
            return abs(abs(np.vdot(u, v)) - 1) < 1e-8

        def sameB(B, C):
            return all(any(same(u, v) for v in C) for u in B)
        # distinct bases of cfg
        dal = []
        for B in al:
            if not any(sameB(B, C) for C in dal):
                dal.append(B)
        ok = len(dal) == len(ex) and all(any(sameB(B, C) for C in dal) for B in ex)
        ordered = ok and all(sameB(ex[i], dal[i]) for i in range(len(ex)))
        res.append((c['name'], ok, ordered))
    return res


def main():
    out_json = sys.argv[1]
    files = sys.argv[2:]
    cfgs = json.load(open(CFG))
    summary = {}
    for f in files:
        cert = json.load(open(f))
        bases = build(cert)
        m = len(bases)
        assert m == cert['m'], 'm mismatch'
        cmp = compare_with_cfg(bases, cert['name'], cfgs)
        recs = []
        allok = True
        for P in cert['points']:
            lb = P.get('lower_bound_settings')
            if lb is None:
                recs.append({'label': P['label'], 'certified': False})
                continue
            G = parse(P['G'])
            okG = is_herm(G) and trace_prod([[ONE if i == j else ZERO for j in range(3)] for i in range(3)], G) == ONE and psd3(G)
            words = [tuple(w) for w in P['words']]
            okW = len(set(words)) == len(words) and all(len(w) == m and all(o in (0, 1, 2) for o in w) for w in words)
            okW = okW and lb == len(words)
            pairs = {}
            for c in P['pairs']:
                pairs[(tuple(c['pair'][0]), tuple(c['pair'][1]))] = c
            okP = True
            minval = None
            for u, v in itertools.combinations(words, 2):
                c = pairs.get((u, v)) or pairs.get((v, u))
                if c is None or c.get('H'):
                    okP = False
                    break
                H = parse(c['H_pair'])
                if not is_herm(H):
                    okP = False
                    break
                R1 = [bases[x][o] for x, o in enumerate(c['pair'][0])]
                R2 = [bases[x][o] for x, o in enumerate(c['pair'][1])]
                for a in R1:
                    for b in R2:
                        cr = vcross(a, b)
                        if iszero(cr):
                            if not psd_perp(H, a):
                                okP = False
                        else:
                            vv = [cj(t) for t in cr]
                            q = herm_form(H, vv, vv)
                            assert isreal(q)
                            if q[0] < 0:
                                okP = False
                    if not okP:
                        break
                if not okP:
                    break
                t = trace_prod(H, G)
                assert isreal(t)
                if not t[0] < 0:
                    okP = False
                    break
                minval = t[0] if minval is None else max(minval, t[0])
            isI3 = all(G[i][j] == (E(Fr(1, 3)) if i == j else ZERO) for i in range(3) for j in range(3))
            ok = okG and okW and okP
            allok &= ok
            recs.append({'label': P['label'], 'certified': True, 'ok': ok, 'okG': okG, 'okWords': okW, 'okPairs': okP,
                         'bound': lb, 'is_I3': isI3, 'Gkey': json.dumps(P['G']),
                         'max_trHG': float(minval) if minval is not None else None})
        cert_recs = [r for r in recs if r['certified']]
        distinct = len(set(r['Gkey'] for r in cert_recs))
        summary[os.path.basename(f)] = {'name': cert['name'], 'm': m, 'cfg_match': cmp, 'all_ok': allok,
                                        'n_points': len(recs), 'n_certified': len(cert_recs),
                                        'n_distinct_certified': distinct,
                                        'n_I3_copies': sum(r['is_I3'] for r in cert_recs),
                                        'bounds': sorted(set(r['bound'] for r in cert_recs)),
                                        'below8': [(r['label'], r['bound'], r['is_I3']) for r in cert_recs if r['bound'] < 8],
                                        'points': [{k: v for k, v in r.items() if k != 'Gkey'} for r in recs]}
        print(os.path.basename(f), cert['name'], 'cfg', cmp, 'all_ok', allok, 'cert', len(cert_recs), 'distinct', distinct,
              'I3', summary[os.path.basename(f)]['n_I3_copies'], 'below8', summary[os.path.basename(f)]['below8'], flush=True)
        json.dump(summary, open(out_json, 'w'), indent=1)


if __name__ == '__main__':
    main()
