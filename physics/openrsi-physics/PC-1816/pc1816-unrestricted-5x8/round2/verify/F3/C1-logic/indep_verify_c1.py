#!/usr/bin/env python3
"""Independent exact re-verification (adversarial audit, claim C1) of the
certificate data/t1_exact_cert.json of track F3:
  mubF6_s5:000|001|002|004|010 needs >= 12 Bob settings at G = I.

Written from scratch; shares no code with verify_t1_exact.py /
verify_wcert_fourier.py.  Standard library only.

Arithmetic: Q(sqrt3, i) = Q(zeta12).  An element is a 4-tuple of Fractions
(a, b, c, d) meaning (a + b sqrt3) + i (c + d sqrt3).  zeta12 is built as
sqrt3/2 + i/2 and its powers by repeated multiplication (no tables).
Sign of a real a + b sqrt3 decided exactly.

Steps
  A. Configuration rebuilt from its DEFINITION (lib/mub_family.py naming):
     std basis + diag(z^e) F, z = exp(i pi/3), F_kj = w^(kj), w = exp(2 pi i/3),
     e in (000, 001, 002, 004, 010), columns j = 0, 1, 2.  Exact orthogonality.
     Ray-by-ray exact parallelism with the cert's exact_rays (this fixes the
     word indexing, words = base-3 digits, first setting most significant).
  B. mu: keys distinct integers in [0, 3^6), numerators positive, sum 216.
  C. Generators: every special line (common perpendicular of two
     non-parallel rays, any settings) and every ray class (plane a^perp).
     Masks over supp(mu) by exact orthogonality / parallelism.
  D. Heavy closed sets by BFS over intersections (different traversal);
     check EVERY heavy closed set contains a certified set (direct check, not
     via minimality); also list minimal ones and compare with the cert sets.
  E. Separators: Z Hermitian, tr Z < 0, v^dag Z v >= 0 on lines of E(K),
     compression of Z to a^perp PSD on planes of E(K), where a^perp is spanned
     by x_j = conj(a_j) e_k - conj(a_k) e_j (different basis than the track's).
Usage: python3 -B indep_verify_c1.py [cert.json]
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'

Z0 = (Fr(0), Fr(0), Fr(0), Fr(0))
O1 = (Fr(1), Fr(0), Fr(0), Fr(0))


def rmul(a, b, c, d):  # (a + b s)(c + d s), s = sqrt3
    return a * c + 3 * b * d, a * d + b * c


def M(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    rr = rmul(a1, b1, a2, b2)
    ii = rmul(c1, d1, c2, d2)
    ri = rmul(a1, b1, c2, d2)
    ir = rmul(c1, d1, a2, b2)
    return (rr[0] - ii[0], rr[1] - ii[1], ri[0] + ir[0], ri[1] + ir[1])


def A(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def S(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def C(x):
    return (x[0], x[1], -x[2], -x[3])


def isz(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0


def rsign(x):
    if x[2] != 0 or x[3] != 0:
        raise AssertionError('not real')
    p, q = x[0], x[1]
    if p >= 0 and q >= 0:
        return 0 if (p == 0 and q == 0) else 1
    if p <= 0 and q <= 0:
        return -1
    # opposite signs: compare p^2 with 3 q^2
    if p > 0:   # q < 0: p + q s > 0 iff p^2 > 3 q^2
        return 1 if p * p > 3 * q * q else -1
    return 1 if 3 * q * q > p * p else -1


ZETA = (Fr(0), Fr(1, 2), Fr(1, 2), Fr(0))      # sqrt3/2 + i/2
POW = [O1]
for _ in range(23):
    POW.append(M(POW[-1], ZETA))
assert POW[12] == O1 and POW[3] == (Fr(0), Fr(0), Fr(1), Fr(0)) and POW[6] == (Fr(-1), Fr(0), Fr(0), Fr(0))


def zp(n):
    return POW[n % 12]


def hdot(u, v):  # u^dag v
    s = Z0
    for x, y in zip(u, v):
        s = A(s, M(C(x), y))
    return s


def crs(u, v):
    return [S(M(u[1], v[2]), M(u[2], v[1])), S(M(u[2], v[0]), M(u[0], v[2])), S(M(u[0], v[1]), M(u[1], v[0]))]


def par(u, v):
    return all(isz(x) for x in crs(u, v))


def qform(Z, u, v):  # u^dag Z v
    s = Z0
    for i in range(3):
        if isz(u[i]):
            continue
        cu = C(u[i])
        for j in range(3):
            if isz(v[j]) or isz(Z[i][j]):
                continue
            s = A(s, M(M(cu, Z[i][j]), v[j]))
    return s


def build_config():
    """std basis + diag(z^e) F, z = zeta12^2, w = zeta12^4, columns j."""
    S_e = [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4), (0, 1, 0)]
    bases = [[[O1 if i == k else Z0 for i in range(3)] for k in range(3)]]
    for e in S_e:
        B = []
        for j in range(3):
            # entry k: z^{e_k} w^{k j} = zeta12^{2 e_k + 4 k j}
            B.append([zp(2 * e[k] + 4 * k * j) for k in range(3)])
        bases.append(B)
    return bases


def main(path=None, quiet=False):
    t0 = time.time()
    path = path or os.path.join(FAM, 'data', 't1_exact_cert.json')
    cert = json.load(open(path)) if isinstance(path, str) else path
    log = {}
    # ---------------- A. configuration
    bases = build_config()
    m = len(bases)
    for B in bases:
        for i in range(3):
            assert rsign(hdot(B[i], B[i])) > 0
            for j in range(i + 1, 3):
                assert isz(hdot(B[i], B[j])), 'not orthogonal'
    # distinct bases (no ray of one basis parallel to a ray of another basis, as whole bases)
    for x, y in itertools.combinations(range(m), 2):
        assert not all(any(par(u, v) for v in bases[y]) for u in bases[x]), 'duplicate basis'
    # cert rays parallel ray by ray (same order)
    def cray(r):
        if r[0] == 'e':
            return [O1 if i == r[1] else Z0 for i in range(3)]
        return [zp(n) for n in r[1]]
    cr = [[cray(r) for r in B] for B in cert['exact_rays']]
    assert len(cr) == m
    for B, D in zip(bases, cr):
        assert len(D) == 3
        for u, v in zip(B, D):
            assert par(u, v), 'cert ray differs from definition'
    R = [u for B in bases for u in B]            # slot 3x + o
    # parallel classes of rays across settings
    npar = sum(1 for i, j in itertools.combinations(range(len(R)), 2) if par(R[i], R[j]))
    log['parallel_ray_pairs'] = npar
    # ---------------- B. mu
    mu_raw = cert['mu_numerators_over_18']
    keys = [int(k) for k in mu_raw]
    assert len(set(keys)) == len(keys)
    assert all(0 <= k < 3 ** m for k in keys), 'word index out of range'
    assert all(str(int(k)) == k for k in mu_raw), 'non-canonical key'
    mu = {int(k): int(v) for k, v in mu_raw.items()}
    assert all(isinstance(v, int) and v > 0 for v in mu_raw.values())
    assert sum(mu.values()) == 216, 'mu total != 12'
    supp = sorted(mu)
    ns = len(supp)
    Wt = [mu[w] for w in supp]

    def word(w):
        return tuple((w // 3 ** (m - 1 - x)) % 3 for x in range(m))
    assert [word(w) for w in range(3 ** m)] == list(itertools.product(range(3), repeat=m))
    wr = [[R[3 * x + o] for x, o in enumerate(word(w))] for w in supp]
    # ---------------- C. generators
    lines = []
    for i, j in itertools.combinations(range(len(R)), 2):
        if par(R[i], R[j]):
            continue
        v = [C(x) for x in crs(R[i], R[j])]
        assert isz(hdot(R[i], v)) and isz(hdot(R[j], v)) and not all(isz(x) for x in v)
        if not any(par(v, q) for q in lines):
            lines.append(v)
    planes = []
    for a in R:
        if not any(par(a, b) for b in planes):
            planes.append(a)
    lmask = []
    for v in lines:
        mk = 0
        for t in range(ns):
            if any(isz(hdot(a, v)) for a in wr[t]):
                mk |= 1 << t
        lmask.append(mk)
    pmask = []
    for a in planes:
        mk = 0
        for t in range(ns):
            if any(par(a, b) for b in wr[t]):
                mk |= 1 << t
        pmask.append(mk)
    log.update(lines=len(lines), planes=len(planes), support=ns)
    masks = lmask + pmask
    full = (1 << ns) - 1

    def weight(Sx):
        s = 0
        t = 0
        while Sx:
            if Sx & 1:
                s += Wt[t]
            Sx >>= 1
            t += 1
        return s
    # fast weight table
    h = ns // 2
    lo = [weight(x) for x in range(1 << h)]
    hi = [weight(x << h) for x in range(1 << (ns - h))]
    lm = (1 << h) - 1

    def wfast(Sx):
        return lo[Sx & lm] + hi[Sx >> h]
    assert wfast(full) == 216
    # ---------------- D. heavy closed sets (BFS)
    heavy = {full}
    stack = [full]
    while stack:
        Sx = stack.pop()
        for mk in masks:
            T = Sx & mk
            if T != Sx and T not in heavy and wfast(T) > 18:
                heavy.add(T)
                stack.append(T)
    idx = {w: t for t, w in enumerate(supp)}
    certK = []
    for cc in cert['certificates']:
        K = 0
        for w in cc['set']:
            K |= 1 << idx[int(w)]
        certK.append(K)
    certset = set(certK)
    # direct check: every heavy closed set contains a certified set
    ck = sorted(certset, key=lambda K: bin(K).count('1'))
    uncovered = 0
    for Sx in heavy:
        comp = full ^ Sx
        if not any((K & comp) == 0 for K in ck):
            uncovered += 1
    assert uncovered == 0, '%d heavy closed sets without certified subset' % uncovered
    # minimal heavy closed sets (single-mask criterion) vs cert sets
    minimal = [Sx for Sx in heavy if all((Sx & mk) == Sx or wfast(Sx & mk) <= 18 for mk in masks)]
    log.update(heavy_closed=len(heavy), minimal=len(minimal), cert_sets=len(certset),
               cert_sets_heavy_closed=sum(1 for K in certset if K in heavy),
               minimal_not_certified=sum(1 for Sx in minimal if Sx not in certset))
    # ---------------- E. separators
    nsep = 0
    min_line_val = None
    for cc, K in zip(cert['certificates'], certK):
        Zr = cc['Z']
        Z = [[(Fr(Zr[i][j][0]), Fr(0), Fr(Zr[i][j][1]), Fr(0)) for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(3):
                assert Z[i][j] == C(Z[j][i]), 'not Hermitian'
        tr = A(A(Z[0][0], Z[1][1]), Z[2][2])
        assert rsign(tr) < 0, 'trace not negative'
        for v, mk in zip(lines, lmask):
            if mk & K == K:
                val = qform(Z, v, v)
                assert rsign(val) >= 0, 'line violated'
        for a, mk in zip(planes, pmask):
            if mk & K == K:
                k = next(i for i in range(3) if not isz(a[i]))
                b = [C(x) for x in a]
                xs = []
                for j in range(3):
                    if j == k:
                        continue
                    x = [Z0, Z0, Z0]
                    x[k] = b[j]
                    x[j] = S(Z0, b[k])
                    assert isz(hdot(a, x))
                    xs.append(x)
                m11 = qform(Z, xs[0], xs[0])
                m22 = qform(Z, xs[1], xs[1])
                m12 = qform(Z, xs[0], xs[1])
                det = S(M(m11, m22), M(m12, C(m12)))
                assert rsign(m11) >= 0 and rsign(m22) >= 0 and rsign(det) >= 0, 'plane violated'
        nsep += 1
    log['separators_verified'] = nsep
    log['time_s'] = round(time.time() - t0, 1)
    log['verdict'] = 'PASS: every excludable word set has mu <= 1 at G = I; mu total 12 => >= 12 Bob settings'
    if not quiet:
        print(json.dumps(log))
    return log


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main(sys.argv[1] if len(sys.argv) > 1 else None)
