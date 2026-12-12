#!/usr/bin/env python3
"""Independent exact re-check of claim C2 (track F3): W-emptiness certificates
for 69 Fourier phase-copy orbits.  Python standard library only.

Written independently of the track's verify_wcert_fourier.py / wcert_fourier.py.
Only the INPUT data (data/wcert_fourier.json) is read from the track; the
configurations are rebuilt from their NAMES (definition of the family:
std basis + diag(z^e) F, z = exp(2 pi i/N), F the 3x3 Fourier matrix).

Arithmetic: K = Q(sqrt3)(i).  An element is a 4-tuple of Fractions
(a, b, c, d) meaning (a + b sqrt3) + i (c + d sqrt3).  (The track uses the
power basis of Q(zeta12) modulo Phi_12; this is a different representation.)
Signs of real elements p + q sqrt3 are decided exactly.

PSD tests (different from the track's 2x2 plane-basis test):
 * H PSD on a^perp  <=>  M = P H P is PSD, P = (a^dag a) I - a a^dag (a positive
   multiple of the projector onto a^perp).  M is Hermitian with M a = 0, so its
   eigenvalues are 0, l1, l2 and M is PSD iff tr M >= 0 and E2(M) >= 0
   (E2 = sum of principal 2x2 minors = l1 l2).  det M = 0 is asserted.
 * S = -(sum_j H_j) positive definite  <=>  tr S > 0, E2(S) > 0, det S > 0
   (char. polynomial of a Hermitian matrix is real-rooted; all roots > 0 iff
   all elementary symmetric functions are > 0).

Logic of the certificate (re-derived): if word w is excludable at G by one Bob
setting, G = sum_x X_x with X_x PSD and X_x a_x = 0 (a_x the ray of w for
setting x), hence tr(G H) = sum_x tr(X_x P_x H P_x) >= 0 whenever H is PSD
on every a_x^perp.  If every w_j were excludable at some PSD G != 0 then
tr(G sum_j H_j) >= 0, contradicting -(sum_j H_j) > 0.  So W is empty.

Run: python3 -B indep_verify_c2.py <path to wcert_fourier.json> <out.json>
"""
import json
import sys
import time
from fractions import Fraction as Fr

# ---------------------------------------------------------------- field K
Z = (Fr(0), Fr(0), Fr(0), Fr(0))
ONE = (Fr(1), Fr(0), Fr(0), Fr(0))


def q3mul(p1, q1, p2, q2):
    return p1 * p2 + 3 * q1 * q2, p1 * q2 + q1 * p2


def kmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    rr = q3mul(a1, b1, a2, b2)
    ii = q3mul(c1, d1, c2, d2)
    ri = q3mul(a1, b1, c2, d2)
    ir = q3mul(c1, d1, a2, b2)
    return (rr[0] - ii[0], rr[1] - ii[1], ri[0] + ir[0], ri[1] + ir[1])


def kadd(x, y):
    return tuple(u + v for u, v in zip(x, y))


def ksub(x, y):
    return tuple(u - v for u, v in zip(x, y))


def kneg(x):
    return tuple(-u for u in x)


def kconj(x):
    return (x[0], x[1], -x[2], -x[3])


def kzero(x):
    return all(u == 0 for u in x)


def kscal(r, x):
    return tuple(Fr(r) * u for u in x)


def sign_q3(p, q):
    """exact sign of p + q sqrt3, p, q rational."""
    if p == 0 and q == 0:
        return 0
    if p >= 0 and q >= 0:
        return 1
    if p <= 0 and q <= 0:
        return -1
    # opposite signs, both nonzero
    lhs, rhs = p * p, 3 * q * q
    if lhs > rhs:
        return 1 if p > 0 else -1
    if rhs > lhs:
        return 1 if q > 0 else -1
    raise AssertionError('p^2 = 3 q^2 with p, q rational nonzero is impossible')


def ksign_real(x):
    assert x[2] == 0 and x[3] == 0, ('not real', x)
    return sign_q3(x[0], x[1])


def kpow(x, n):
    out = ONE
    for _ in range(n):
        out = kmul(out, x)
    return out


# exact constants, written from cos/sin values
Z12 = (Fr(0), Fr(1, 2), Fr(1, 2), Fr(0))      # cos 30 + i sin 30 = sqrt3/2 + i/2
Z6 = (Fr(1, 2), Fr(0), Fr(0), Fr(1, 2))       # 1/2 + i sqrt3/2
W3 = (Fr(-1, 2), Fr(0), Fr(0), Fr(1, 2))      # -1/2 + i sqrt3/2
assert kpow(Z12, 12) == ONE and kpow(Z12, 6) == kneg(ONE) and kpow(Z12, 4) == W3
assert kpow(Z6, 6) == ONE and kpow(Z6, 3) == kneg(ONE) and kpow(Z6, 2) == W3
assert kpow(W3, 3) == ONE and not kzero(ksub(W3, ONE))
ROOT = {6: Z6, 12: Z12}

# ---------------------------------------------------------------- linear algebra
def inner(u, v):          # u^dag v
    s = Z
    for x, y in zip(u, v):
        s = kadd(s, kmul(kconj(x), y))
    return s


def parallel(u, v):
    for i in range(3):
        for j in range(i + 1, 3):
            if not kzero(ksub(kmul(u[i], v[j]), kmul(u[j], v[i]))):
                return False
    return True


def matmul(A, B):
    return [[_dot3(A[i][0], B[0][j], A[i][1], B[1][j], A[i][2], B[2][j]) for j in range(3)] for i in range(3)]


def _dot3(a0, b0, a1, b1, a2, b2):
    return kadd(kadd(kmul(a0, b0), kmul(a1, b1)), kmul(a2, b2))


def proj_perp(a):
    """P = (a^dag a) I - a a^dag."""
    n = inner(a, a)
    return [[ksub(n if i == j else Z, kmul(a[i], kconj(a[j]))) for j in range(3)] for i in range(3)]


def tr(M):
    return kadd(kadd(M[0][0], M[1][1]), M[2][2])


def e2(M):
    s = Z
    for i in range(3):
        for j in range(i + 1, 3):
            s = kadd(s, ksub(kmul(M[i][i], M[j][j]), kmul(M[i][j], M[j][i])))
    return s


def det(M):
    t1 = kmul(M[0][0], ksub(kmul(M[1][1], M[2][2]), kmul(M[1][2], M[2][1])))
    t2 = kmul(M[0][1], ksub(kmul(M[1][0], M[2][2]), kmul(M[1][2], M[2][0])))
    t3 = kmul(M[0][2], ksub(kmul(M[1][0], M[2][1]), kmul(M[1][1], M[2][0])))
    return kadd(ksub(t1, t2), t3)


def is_hermitian(M):
    return all(M[i][j] == kconj(M[j][i]) for i in range(3) for j in range(3))


# ---------------------------------------------------------------- configurations from names
def bases_from_name(name):
    """std basis + diag(z^e) F for each 3-digit code e in the name."""
    fam, codes = name.split(':')
    N = int(fam.split('_')[0][len('mubF'):])
    s = int(fam.split('_s')[1])
    codes = codes.split('|')
    assert len(codes) == s, name
    z = ROOT[N]
    bases = [[[ONE if i == k else Z for i in range(3)] for k in range(3)]]
    for c in codes:
        assert len(c) == 3
        e = [int(ch) for ch in c]
        B = []
        for k in range(3):
            # column k of F: (1, w^k, w^{2k}) (times 1/sqrt3, irrelevant for rays)
            col = [ONE, kpow(W3, k), kpow(W3, 2 * k)]
            B.append([kmul(kpow(z, e[i] % N), col[i]) for i in range(3)])
        bases.append(B)
    return N, bases


def ray_from_label(r):
    if r[0] == 'e':
        return [ONE if i == r[1] else Z for i in range(3)]
    assert r[0] == 'f'
    return [kpow(Z12, int(n) % 12) for n in r[1]]


def is_basis(B):
    if len(B) != 3:
        return False
    for i in range(3):
        if kzero(inner(B[i], B[i])):
            return False
        for j in range(i + 1, 3):
            if not kzero(inner(B[i], B[j])):
                return False
    return True


def same_basis(B1, B2):
    return all(any(parallel(u, v) for v in B2) for u in B1) and all(any(parallel(u, v) for u in B1) for v in B2)


def parse_H(Hraw):
    return [[(Fr(Hraw[i][j][0]), Fr(0), Fr(Hraw[i][j][1]), Fr(0)) for j in range(3)] for i in range(3)]


# ---------------------------------------------------------------- certificate check
def check(rays, Hs, words, detail=False):
    """rays[x][o] exact vectors; returns (ok, info)."""
    m = len(rays)
    if len(Hs) != len(words) or not words:
        return False, 'length mismatch'
    P = {(x, o): proj_perp(rays[x][o]) for x in range(m) for o in range(3)}
    S = [[Z] * 3 for _ in range(3)]
    nplane = 0
    for H, w in zip(Hs, words):
        if len(w) != m or any(o not in (0, 1, 2) for o in w):
            return False, 'bad word %s' % (w,)
        if not is_hermitian(H):
            return False, 'H not Hermitian'
        for i in range(3):
            for j in range(3):
                S[i][j] = ksub(S[i][j], H[i][j])
        for x, o in enumerate(w):
            Pm = P[(x, o)]
            M = matmul(matmul(Pm, H), Pm)
            assert kzero(det(M)), 'det of compressed matrix not zero'
            if ksign_real(tr(M)) < 0 or ksign_real(e2(M)) < 0:
                return False, 'plane test failed at word %s setting %d' % (w, x)
            nplane += 1
    assert is_hermitian(S)
    sg = (ksign_real(tr(S)), ksign_real(e2(S)), ksign_real(det(S)))
    if not all(g > 0 for g in sg):
        return False, 'S not positive definite, signs %s' % (sg,)
    return True, {'plane_tests': nplane, 'S_signs': sg}


def main():
    cert_path, out_path = sys.argv[1], sys.argv[2]
    certs = json.load(open(cert_path))
    t0 = time.time()
    res = {}
    n_ok = n_fail = 0
    neg = {'rotate': [0, 0], 'shift_S': [0, 0], 'shift_plane': [0, 0]}
    for name in sorted(certs):
        c = certs[name]
        rec = {'track_ok_flag': c.get('ok')}
        N, nb = bases_from_name(name)
        rays = [[ray_from_label(r) for r in B] for B in c['exact_rays']]
        # (1) cert rays are orthogonal bases, and the SET of bases equals the named configuration
        rec['cert_bases_orthogonal'] = all(is_basis(B) for B in rays)
        rec['named_bases_orthogonal'] = all(is_basis(B) for B in nb)
        rec['n_settings'] = len(rays)
        rec['n_named'] = len(nb)
        match = (len(rays) == len(nb)
                 and all(sum(1 for D in nb if same_basis(B, D)) == 1 for B in rays)
                 and all(sum(1 for B in rays if same_basis(B, D)) == 1 for D in nb))
        rec['bases_match_name'] = match
        # distinctness of the named bases
        rec['named_bases_distinct'] = all(not same_basis(nb[i], nb[j]) for i in range(len(nb)) for j in range(i + 1, len(nb)))
        Hs = [parse_H(H) for H in c['H']]
        words = [tuple(w) for w in c['words']]
        rec['n_words'] = len(words)
        ok, info = check(rays, Hs, words)
        rec['cert_ok'] = ok
        rec['info'] = info if isinstance(info, str) else {'plane_tests': info['plane_tests']}
        allok = ok and match and rec['cert_bases_orthogonal'] and rec['named_bases_orthogonal'] and rec['named_bases_distinct']
        rec['all_ok'] = allok
        n_ok += allok
        n_fail += not allok
        # ---- negative controls (each must be rejected)
        if len(words) > 1:
            okr, _ = check(rays, Hs, words[1:] + words[:1])
            neg['rotate'][0 if not okr else 1] += 1
            rec['neg_rotate_rejected'] = not okr
        # shift_S: H_0 + t I with t = (tr S)/1 * 2 (rational, > largest eigenvalue of S) -> S not PD
        trS = Fr(0)
        for H in Hs:
            trS -= H[0][0][0] + H[1][1][0] + H[2][2][0]
        t = 2 * trS + 1
        H0 = [[kadd(Hs[0][i][j], (t, Fr(0), Fr(0), Fr(0))) if i == j else Hs[0][i][j] for j in range(3)] for i in range(3)]
        oks, _ = check(rays, [H0] + Hs[1:], words)
        neg['shift_S'][0 if not oks else 1] += 1
        rec['neg_shiftS_rejected'] = not oks
        # shift_plane: H_0 - t I with t larger than the largest eigenvalue of H_0 compressed to the
        # first ray's plane (bounded by the Frobenius norm squared + 1) -> that plane test fails
        fro = sum(Hs[0][i][j][0] ** 2 + Hs[0][i][j][2] ** 2 for i in range(3) for j in range(3))
        t2 = fro + 1
        H0b = [[ksub(Hs[0][i][j], (t2, Fr(0), Fr(0), Fr(0))) if i == j else Hs[0][i][j] for j in range(3)] for i in range(3)]
        okp, infp = check(rays, [H0b] + Hs[1:], words)
        neg['shift_plane'][0 if not okp else 1] += 1
        rec['neg_shiftplane_rejected'] = (not okp) and isinstance(infp, str) and infp.startswith('plane')
        res[name] = rec
        print(name, 'N', N, 'settings', len(rays), 'words', len(words), 'bases_match', match, 'cert_ok', ok,
              'neg(rot,S,plane) rejected', rec.get('neg_rotate_rejected'), rec['neg_shiftS_rejected'],
              rec['neg_shiftplane_rejected'], flush=True)
    summ = {'n_certs': len(certs), 'n_all_ok': n_ok, 'n_fail': n_fail,
            'neg_controls_[rejected,accepted]': neg, 'seconds': round(time.time() - t0, 1)}
    print('SUMMARY', json.dumps(summ))
    json.dump({'summary': summ, 'per_orbit': res}, open(out_path, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
