#!/usr/bin/env python3
"""Independent exact re-verification of the W-emptiness certificates of track F3
(claim C2): round2/fourier/family/data/wcert_fourier.json.

Written from scratch for the audit; it shares no code with the track.
Differences from the track's verifier (verify_wcert_fourier.py):
  * arithmetic in Q(i, sqrt3) written as alpha + beta*sqrt3 with alpha, beta in
    Q(i) (pairs of Fractions), not as polynomials in zeta12;
  * the configuration is REBUILT FROM THE ORBIT NAME (std basis + columns of
    diag(z^e) F, z = exp(2 pi i/N)), independently of the cfg files; the
    certificate's exact rays are then matched to it exactly (parallel test by
    2x2 minors, bijection of bases);
  * "H PSD on a^perp" is tested through M = P H P, P = |a|^2 I - a a^dagger
    (M a = 0 is checked; then M PSD iff tr M >= 0 and e2(M) >= 0);
  * "-(sum H_j) positive definite" is tested by e1, e2, e3 > 0 (characteristic
    polynomial coefficients) instead of leading principal minors;
  * the number of H matrices must equal the number of words, every word must
    have exactly one index in {0,1,2} per basis.
Also: float cross-check of every exact sign with numpy eigenvalues, the cfg
files' float rays against the name-built rays, negative controls.
Writes indep_verify_wcert.json next to this script.
"""
import json
import os
import sys
import time
from fractions import Fraction as Fr

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))

# ----------------------------------------------------------------- Q(i)
Z0 = (Fr(0), Fr(0))


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qconj(x):
    return (x[0], -x[1])


# ------------------------------------------------- Q(i, sqrt3): (alpha, beta)
KZ = (Z0, Z0)
K1 = ((Fr(1), Fr(0)), Z0)


def kadd(x, y):
    return (qadd(x[0], y[0]), qadd(x[1], y[1]))


def ksub(x, y):
    return (qsub(x[0], y[0]), qsub(x[1], y[1]))


def kmul(x, y):
    a, b = x
    c, d = y
    bd = qmul(b, d)
    return (qadd(qmul(a, c), (3 * bd[0], 3 * bd[1])), qadd(qmul(a, d), qmul(b, c)))


def kconj(x):
    return (qconj(x[0]), qconj(x[1]))


def kzero(x):
    return x[0][0] == 0 and x[0][1] == 0 and x[1][0] == 0 and x[1][1] == 0


def kfloat(x):
    return complex(float(x[0][0]), float(x[0][1])) + complex(float(x[1][0]), float(x[1][1])) * 3 ** .5


def ksign(x):
    """exact sign of a real element p + q sqrt3."""
    (p, pi), (q, qi) = x
    if pi != 0 or qi != 0:
        raise ValueError('not real')
    sp = (p > 0) - (p < 0)
    sq = (q > 0) - (q < 0)
    if sq == 0:
        return sp
    if sp == 0:
        return sq
    if sp == sq:
        return sp
    d = p * p - 3 * q * q
    sd = (d > 0) - (d < 0)
    return sp * sd


def kpow(x, n):
    r = K1
    for _ in range(n):
        r = kmul(r, x)
    return r


ZETA = ((Fr(0), Fr(1, 2)), (Fr(1, 2), Fr(0)))      # i/2 + sqrt3/2 = exp(i pi/6)
I_K = ((Fr(0), Fr(1)), Z0)
assert kpow(ZETA, 12) == K1 and kpow(ZETA, 6) == ((Fr(-1), Fr(0)), Z0) and kpow(ZETA, 3) == I_K
assert abs(kfloat(ZETA) - np.exp(1j * np.pi / 6)) < 1e-15
ZP = [kpow(ZETA, n) for n in range(12)]
OMEGA = ZP[4]


# ------------------------------------------------------------ vectors
def hdot(u, v):         # u^dagger v
    s = KZ
    for a, b in zip(u, v):
        s = kadd(s, kmul(kconj(a), b))
    return s


def parallel(u, v):
    for i in range(3):
        for j in range(i + 1, 3):
            if not kzero(ksub(kmul(u[i], v[j]), kmul(u[j], v[i]))):
                return False
    return True


def same_basis(B1, B2):
    return all(any(parallel(u, v) for v in B2) for u in B1) and all(any(parallel(u, v) for u in B1) for v in B2)


def std_basis():
    return [[K1 if i == k else KZ for i in range(3)] for k in range(3)]


def parse_name(name):
    fam, codes = name.split(':')
    N = int(fam[len('mubF'):fam.index('_')])
    s = int(fam[fam.index('_s') + 2:])
    es = []
    for c in codes.split('|'):
        e = (int(c[0]), int(c[1]), int(c[2:]))
        assert '%d%d%d' % e == c and e[0] == 0 and e[1] < N // 3 and e[2] < N, (name, c)
        es.append(e)
    assert len(es) == s, name
    return N, es


def fourier_copy(e, N):
    step = 12 // N                     # z = zeta12^step
    B = []
    for j in range(3):
        B.append([ZP[(step * e[0]) % 12], kmul(ZP[(step * e[1]) % 12], ZP[(4 * j) % 12]),
                  kmul(ZP[(step * e[2]) % 12], ZP[(8 * j) % 12])])
    return B


def name_config(name):
    N, es = parse_name(name)
    return [std_basis()] + [fourier_copy(e, N) for e in es]


def cert_ray(r):
    if r[0] == 'e':
        return [K1 if i == r[1] else KZ for i in range(3)]
    return [ZP[n % 12] for n in r[1]]


# ------------------------------------------------------------ matrices
def mmul(A, B):
    return [[kadd(kadd(kmul(A[i][0], B[0][j]), kmul(A[i][1], B[1][j])), kmul(A[i][2], B[2][j]))
             for j in range(3)] for i in range(3)]


def e1e2e3(M):
    e1 = kadd(kadd(M[0][0], M[1][1]), M[2][2])
    m01 = ksub(kmul(M[0][0], M[1][1]), kmul(M[0][1], M[1][0]))
    m02 = ksub(kmul(M[0][0], M[2][2]), kmul(M[0][2], M[2][0]))
    m12 = ksub(kmul(M[1][1], M[2][2]), kmul(M[1][2], M[2][1]))
    e2 = kadd(kadd(m01, m02), m12)
    det = kadd(ksub(kmul(M[0][0], m12), kmul(M[0][1], ksub(kmul(M[1][0], M[2][2]), kmul(M[1][2], M[2][0])))),
               kmul(M[0][2], ksub(kmul(M[1][0], M[2][1]), kmul(M[1][1], M[2][0]))))
    return e1, e2, det


def proj(a):
    n = hdot(a, a)
    return [[ksub(n if i == j else KZ, kmul(a[i], kconj(a[j]))) for j in range(3)] for i in range(3)]


def psd_on_perp(H, a, P=None):
    """exact: is H PSD on a^perp?  returns (bool, float min eigenvalue of H compressed
    to an orthonormal basis of a^perp, computed independently in floating point)."""
    if P is None:
        P = proj(a)
    M = mmul(mmul(P, H), P)
    for i in range(3):       # M a = 0
        s = KZ
        for j in range(3):
            s = kadd(s, kmul(M[i][j], a[j]))
        assert kzero(s)
    e1, e2, _ = e1e2e3(M)
    ok = ksign(e1) >= 0 and ksign(e2) >= 0
    af = np.array([kfloat(x) for x in a])
    af = af / np.linalg.norm(af)
    Hf = np.array([[kfloat(x) for x in row] for row in H])
    Hf = (Hf + Hf.conj().T) / 2
    q, _ = np.linalg.qr(np.column_stack([af, np.eye(3)[:, :2] + 0.123j * np.eye(3)[:, 1:3]]))
    U = q[:, 1:3]                       # orthonormal basis of a^perp
    if abs(np.vdot(af, U[:, 0])) > 1e-12 or abs(np.vdot(af, U[:, 1])) > 1e-12:
        raise AssertionError('bad float basis')
    ev = np.linalg.eigvalsh(U.conj().T @ Hf @ U)
    return ok, float(ev.min())


def check_cert(rb, Hs, words, record=None):
    if len(Hs) != len(words) or not words:
        return False
    S = [[KZ] * 3 for _ in range(3)]
    Pc = {}
    worst = []
    for H, w in zip(Hs, words):
        for i in range(3):
            for j in range(3):
                if H[i][j] != kconj(H[j][i]):
                    return False
                S[i][j] = ksub(S[i][j], H[i][j])
        if len(w) != len(rb) or any(o not in (0, 1, 2) for o in w):
            return False
        for x, o in enumerate(w):
            a = rb[x][o]
            if (x, o) not in Pc:
                Pc[(x, o)] = proj(a)
            ok, mev = psd_on_perp(H, a, Pc[(x, o)])
            worst.append(mev)
            if (ok and mev < -1e-7) or (not ok and mev > 1e-7):     # exact and float disagree
                raise AssertionError('exact/float disagreement %r %r' % (ok, mev))
            if not ok:
                return False
    e1, e2, e3 = e1e2e3(S)
    ok = ksign(e1) > 0 and ksign(e2) > 0 and ksign(e3) > 0
    Sf = np.array([[kfloat(x) for x in row] for row in S])
    lmin = float(np.linalg.eigvalsh((Sf + Sf.conj().T) / 2).min())
    if (ok and lmin < -1e-7) or (not ok and lmin > 1e-7):
        raise AssertionError('exact/float disagreement on S %r %r' % (ok, lmin))
    if record is not None:
        record['min_plane_eig'] = float(min(worst))
        record['lambda_min_minus_sumH'] = lmin
    return ok


def unit_tests():
    # sign function near zero
    t = [((97, -56), 1), ((-97, 56), -1), ((26, -15), 1), ((-26, 15), -1), ((0, 0), 0), ((7, -4), 1),
         ((-7, 4), -1), ((1351, -780), 1), ((0, -1), -1), ((5, 0), 1), ((-2, -1), -1), ((2, 1), 1)]
    for (p, q), s in t:
        assert ksign(((Fr(p), Fr(0)), (Fr(q), Fr(0)))) == s, (p, q)
    e = std_basis()
    H = [[KZ] * 3 for _ in range(3)]
    H[0][0] = ((Fr(-1), Fr(0)), Z0)
    H[1][1] = K1
    H[2][2] = K1
    assert psd_on_perp(H, e[0])[0] and not psd_on_perp(H, e[1])[0] and not psd_on_perp(H, e[2])[0]
    # flat ray (1,1,1): H = -J + 3I... restricted to (1,1,1)^perp equals 3I -> PSD; -H is not
    J = [[((Fr(-1), Fr(0)), Z0) if i != j else ((Fr(2), Fr(0)), Z0) for j in range(3)] for i in range(3)]
    f = [K1, K1, K1]
    assert psd_on_perp(J, f)[0]
    Jm = [[ksub(KZ, x) for x in row] for row in J]
    assert not psd_on_perp(Jm, f)[0]
    # name parser and Fourier copies are orthonormal bases (exact)
    for nm in ('mubF6_s2:000|001', 'mubF12_s3:000|013|029'):
        for B in name_config(nm):
            for i in range(3):
                for j in range(3):
                    v = hdot(B[i], B[j])
                    assert (kzero(v) if i != j else not kzero(v))
    return True


def main():
    t0 = time.time()
    assert unit_tests()
    certs = json.load(open(os.path.join(FAM, 'data', 'wcert_fourier.json')))
    cfg = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(FAM, 'data', f))):
            cfg[c['name']] = c['alice']
    res = {}
    n_ok = n_fail = 0
    neg = {'rotated_words_rejected': 0, 'rotated_words_total': 0,
           'perturbed_basis_rejected': 0, 'perturbed_basis_total': 0,
           'dropped_pair_rejected': 0, 'dropped_pair_total': 0}
    for name in sorted(certs):
        c = certs[name]
        rec = {'ok_flag_in_file': c.get('ok')}
        NB = name_config(name)
        CB = [[cert_ray(r) for r in B] for B in c['exact_rays']]
        # exact bijection between certificate bases and name-built bases
        used = [False] * len(NB)
        match = True
        if len(CB) != len(NB):
            match = False
        else:
            for B in CB:
                hit = [k for k in range(len(NB)) if not used[k] and same_basis(B, NB[k])]
                if not hit:
                    match = False
                    break
                used[hit[0]] = True
        rec['rays_match_name_exactly'] = match and all(used)
        # cert bases are orthogonal bases (exact)
        orth = all(kzero(hdot(B[i], B[j])) if i != j else not kzero(hdot(B[i], B[j]))
                   for B in CB for i in range(3) for j in range(3))
        rec['cert_bases_orthogonal'] = orth
        # cfg file floats vs name-built rays (distinct bases, as sets)
        nbf = [[np.array([kfloat(x) for x in v]) for v in B] for B in NB]
        cff = [[np.array([complex(*z) for z in v]) for v in B] for B in cfg[name]]

        def fsame(u, v):
            return abs(abs(np.vdot(u, v)) - np.linalg.norm(u) * np.linalg.norm(v)) < 1e-9 * np.linalg.norm(u) * np.linalg.norm(v)

        def fbasis(B1, B2):
            return all(any(fsame(u, v) for v in B2) for u in B1) and all(any(fsame(u, v) for u in B1) for v in B2)
        rec['cfg_file_matches_name'] = (len(cff) == len(nbf) and all(any(fbasis(B, D) for D in cff) for B in nbf)
                                        and all(any(fbasis(B, D) for B in nbf) for D in cff))
        Hs = [[[((Fr(p), Fr(q)), Z0) for p, q in row] for row in H] for H in c['H']]
        words = [tuple(w) for w in c['words']]
        rec['n_words'] = len(words)
        rec['n_H'] = len(Hs)
        rec['m_bases'] = len(CB)
        rec['distinct_words'] = len(set(words)) == len(words)
        good = rec['rays_match_name_exactly'] and orth and check_cert(CB, Hs, words, rec)
        rec['certificate_valid'] = bool(good)
        if good:
            n_ok += 1
        else:
            n_fail += 1
            print('FAILED', name, rec, flush=True)
        # negative controls
        if len(words) > 1:
            neg['rotated_words_total'] += 1
            if not check_cert(CB, Hs, words[1:] + words[:1]):
                neg['rotated_words_rejected'] += 1
            neg['dropped_pair_total'] += 1
            if not check_cert(CB, Hs[1:], words[1:]):
                neg['dropped_pair_rejected'] += 1
        # perturbed basis: replace the last Fourier copy e by (e0, e1, e2 + 1)
        N, es = parse_name(name)
        e = es[-1]
        e2 = (e[0], e[1], (e[2] + 1) % N)
        PB = [fourier_copy(e2, N)]
        # put the perturbed basis in the slot of the cert basis matching the last name basis
        k_last = [k for k, B in enumerate(CB) if same_basis(B, NB[-1])][0]
        # keep the ray order: map ray o of CB[k_last] to the perturbed column with the same index j
        # (the name basis column j is diag(z^e) f_j; find j for each cert ray)
        order = []
        for v in CB[k_last]:
            order.append([j for j in range(3) if parallel(v, NB[-1][j])][0])
        CBp = [B if k != k_last else [PB[0][j] for j in order] for k, B in enumerate(CB)]
        neg['perturbed_basis_total'] += 1
        if not check_cert(CBp, Hs, words):
            neg['perturbed_basis_rejected'] += 1
        res[name] = rec
    summ = {'n_certificates_in_file': len(certs), 'n_valid': n_ok, 'n_failed': n_fail,
            'negative_controls': neg, 'time_s': round(time.time() - t0, 1)}
    print(json.dumps(summ, indent=1), flush=True)
    json.dump({'summary': summ, 'per_orbit': res}, open(os.path.join(OUT, 'indep_verify_wcert.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
