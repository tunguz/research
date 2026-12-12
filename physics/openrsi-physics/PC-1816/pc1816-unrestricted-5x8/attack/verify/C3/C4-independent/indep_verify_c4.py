#!/usr/bin/env python3
"""Independent exact re-check of claim C4 (track C3): exact W-emptiness
certificates for 92 complex sign-family (S5) configurations.

Written from scratch; reads ONLY the input data files of the track:
  families/data/wcert_complex.json      (certificates: ring bases, words, H_j)
  families/data/seeds_eis21.json        (Eisenstein seeds, floats)
  families/data/seeds_gauss26.json      (Gaussian seeds, floats)
It does not import any of the track's code.

Differences from the track's verifier (verify_wcerts_complex.py):
  * field arithmetic in Q(sqrt(-d)), d = 1 (Gaussian) or d = 3 (Eisenstein),
    elements a + b*sqrt(-d) with Fractions (the track uses p + q*tau with
    tau^2 = -1 - tau for Eisenstein); conversion p + q*omega =
    (p - q/2) + (q/2) sqrt(-3);
  * PSD of H_j on the plane a^perp is tested via ALL principal minors of the
    3x3 Hermitian matrix Q H_j Q, Q = I - a a^dag / (a^dag a) (exact projector),
    instead of a cross-product basis of the plane and a 2x2 compression;
  * positive definiteness of -sum H_j is tested both by Sylvester's leading
    minors and by an exact LDL^dag factorisation (positive pivots);
  * the S5 configuration is rebuilt INDEPENDENTLY from the seed matrix
    (standard basis + diag(1,s,t) O, s,t = +-1), with every ray turned into an
    exact rank-one projector with entries in (1/k) Z[tau] (rounding of floats
    to the lattice, residual logged; then exactness checks P^2 = P, tr P = 1,
    sum of the basis projectors = I).  The certificate's ring bases must be in
    exact BIJECTION with the distinct bases of this rebuilt configuration
    (exact equality of ray projectors).  This closes the gap that the track's
    verifier only checks numerically that each certificate ray occurs
    somewhere in the configuration file.

Mathematical content of a certificate (checked logic, see reasoning in the
report): if Bob can exclude word w at Alice marginal G (G = rho_A^T, any
state), then G = sum_x Y_x with Y_x PSD supported on a_{x,w_x}^perp; if H is
PSD on every such plane then tr(G H) >= 0.  Summing over the certificate's
words gives tr(G sum H_j) >= 0, impossible for G >= 0, G != 0 when
-sum H_j > 0.  So W is empty: no perfect game at any state, any number of
Bob settings, arbitrary finite Bob POVMs (Alice's projective bases fixed).

Usage: python -B indep_verify_c4.py  (writes indep_results.json next to it)
"""
import cmath
import json
import math
import os
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
FAM = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'families'))
DATA = os.path.join(FAM, 'data')

ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))


# ------------------------------------------------------------------ field Q(sqrt(-d))
class Field:
    """Elements are pairs (a, b) = a + b sqrt(-d), a, b Fractions."""

    def __init__(self, d):
        self.d = d

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1])

    def neg(self, x):
        return (-x[0], -x[1])

    def mul(self, x, y):
        return (x[0] * y[0] - self.d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def conj(self, x):
        return (x[0], -x[1])

    def scal(self, r, x):
        return (r * x[0], r * x[1])

    def norm(self, x):           # |x|^2, a rational
        return x[0] * x[0] + self.d * x[1] * x[1]

    def inv(self, x):
        n = self.norm(x)
        assert n != 0
        return (x[0] / n, -x[1] / n)

    def is_zero(self, x):
        return x[0] == 0 and x[1] == 0

    def is_real(self, x):
        return x[1] == 0

    def to_c(self, x):
        return float(x[0]) + float(x[1]) * 1j * math.sqrt(self.d)

    # conversion from the track's encoding p + q*tau
    def from_tau(self, p, q):
        p, q = Fr(p), Fr(q)
        if self.d == 1:          # tau = i
            return (p, q)
        # tau = omega = -1/2 + sqrt(-3)/2
        return (p - q / 2, q / 2)

    # nearest point of the ring Z[tau] to a complex float (for seed rounding)
    def round_ring(self, z):
        if self.d == 1:
            X, Y = round(z.real), round(z.imag)
            return (Fr(X), Fr(Y)), abs(z - complex(X, Y))
        Y = round(2 * z.imag / math.sqrt(3))
        X = round(z.real + Y / 2)
        w = cmath.exp(2j * cmath.pi / 3)
        return (Fr(X) - Fr(Y, 2), Fr(Y, 2)), abs(z - (X + Y * w))


# ------------------------------------------------------------------ 3x3 matrices over K
def mat_mul(K, A, B):
    return [[sum_(K, [K.mul(A[i][k], B[k][j]) for k in range(3)]) for j in range(3)] for i in range(3)]


def sum_(K, xs):
    s = ZERO
    for x in xs:
        s = K.add(s, x)
    return s


def is_hermitian(K, A):
    return all(A[i][j] == K.conj(A[j][i]) for i in range(3) for j in range(3))


def det2(K, A, i, j):
    return K.sub(K.mul(A[i][i], A[j][j]), K.mul(A[i][j], A[j][i]))


def det3(K, A):
    t1 = K.mul(A[0][0], K.sub(K.mul(A[1][1], A[2][2]), K.mul(A[1][2], A[2][1])))
    t2 = K.mul(A[0][1], K.sub(K.mul(A[1][0], A[2][2]), K.mul(A[1][2], A[2][0])))
    t3 = K.mul(A[0][2], K.sub(K.mul(A[1][0], A[2][1]), K.mul(A[1][1], A[2][0])))
    return K.add(K.sub(t1, t2), t3)


def psd_all_minors(K, A):
    """Hermitian A is PSD iff ALL principal minors are >= 0 (exact)."""
    assert is_hermitian(K, A)
    minors = [A[i][i] for i in range(3)] + [det2(K, A, i, j) for i, j in combinations(range(3), 2)] + [det3(K, A)]
    for m in minors:
        assert K.is_real(m), m
    return all(m[0] >= 0 for m in minors), min(m[0] for m in minors)


def posdef_sylvester(K, A):
    assert is_hermitian(K, A)
    ms = [A[0][0], det2(K, A, 0, 1), det3(K, A)]
    for m in ms:
        assert K.is_real(m)
    return all(m[0] > 0 for m in ms)


def posdef_ldl(K, A):
    """Exact LDL^dag of a Hermitian 3x3 matrix; PD iff all pivots > 0."""
    A = [row[:] for row in A]
    n = 3
    L = [[ZERO] * n for _ in range(n)]
    D = [None] * n
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            s = K.sub(s, K.scal(D[k], K.mul(L[j][k], K.conj(L[j][k]))))
        assert K.is_real(s)
        D[j] = s[0]
        if D[j] <= 0:
            return False, D
        L[j][j] = ONE
        for i in range(j + 1, n):
            t = A[i][j]
            for k in range(j):
                t = K.sub(t, K.scal(D[k], K.mul(L[i][k], K.conj(L[j][k]))))
            L[i][j] = K.scal(1 / D[j], t)
    return True, D


def projector(K, v):
    """Exact rank-one projector v v^dag / (v^dag v) as a 3x3 matrix over K."""
    n = sum(K.norm(x) for x in v)
    assert n != 0
    return [[K.scal(1 / n, K.mul(v[i], K.conj(v[j]))) for j in range(3)] for i in range(3)]


def key(P):
    return tuple(z for row in P for z in row)


def identity():
    return [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]


# ------------------------------------------------------------------ self-test of the field code
def selftest():
    rnd = random.Random(1)
    for d in (1, 3):
        K = Field(d)
        for _ in range(2000):
            x = (Fr(rnd.randint(-50, 50), rnd.randint(1, 9)), Fr(rnd.randint(-50, 50), rnd.randint(1, 9)))
            y = (Fr(rnd.randint(-50, 50), rnd.randint(1, 9)), Fr(rnd.randint(-50, 50), rnd.randint(1, 9)))
            for got, exp in ((K.mul(x, y), K.to_c(x) * K.to_c(y)), (K.add(x, y), K.to_c(x) + K.to_c(y)),
                             (K.conj(x), K.to_c(x).conjugate())):
                assert abs(K.to_c(got) - exp) < 1e-9 * (1 + abs(exp))
            assert abs(K.norm(x) - abs(K.to_c(x)) ** 2) < 1e-9 * (1 + K.norm(x))
        # tau encodings
        for _ in range(500):
            p, q = Fr(rnd.randint(-30, 30), rnd.randint(1, 7)), Fr(rnd.randint(-30, 30), rnd.randint(1, 7))
            tau = 1j if d == 1 else cmath.exp(2j * cmath.pi / 3)
            assert abs(K.to_c(K.from_tau(p, q)) - (float(p) + float(q) * tau)) < 1e-9 * (1 + abs(p) + abs(q))
    # PSD test sanity: a known PSD and a known indefinite matrix
    K = Field(1)
    I3 = identity()
    assert psd_all_minors(K, I3)[0] and posdef_sylvester(K, I3) and posdef_ldl(K, I3)[0]
    # [[0,0,0],[0,1,0],[0,0,-1]] has nonneg leading minors 0,0,0 but is not PSD
    M = [[ZERO] * 3 for _ in range(3)]
    M[1][1] = ONE
    M[2][2] = (Fr(-1), Fr(0))
    assert not psd_all_minors(K, M)[0]
    return True


# ------------------------------------------------------------------ seeds -> exact S5 configuration
SIGNS = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]


def seed_projectors(K, seed):
    """Exact projectors of the 3 seed columns; entries in (1/k) Z[tau]."""
    k = seed['k']
    M = [[complex(*z) for z in row] for row in seed['matrix']]
    projs = []
    maxres = 0.0
    for j in range(3):
        v = [M[i][j] for i in range(3)]
        nv = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nv for x in v]
        P = [[None] * 3 for _ in range(3)]
        for r in range(3):
            for s in range(3):
                z = k * v[r] * v[s].conjugate()
                e, res = K.round_ring(z)
                maxres = max(maxres, res)
                P[r][s] = K.scal(Fr(1, k), e)
        # exactness: Hermitian, idempotent, trace one -> rank-one projector
        assert is_hermitian(K, P)
        P2 = mat_mul(K, P, P)
        assert all(P2[i][j] == P[i][j] for i in range(3) for j in range(3)), 'not idempotent'
        assert sum_(K, [P[i][i] for i in range(3)]) == ONE, 'trace != 1'
        projs.append(P)
    S = [[sum_(K, [Pj[i][j] for Pj in projs]) for j in range(3)] for i in range(3)]
    I3 = identity()
    assert all(S[i][j] == I3[i][j] for i in range(3) for j in range(3)), 'seed columns not an orthonormal basis'
    return projs, maxres


def s5_bases(K, projs):
    """Distinct bases (frozensets of exact projector keys) of std + diag(1,s,t) O."""
    std = []
    for i in range(3):
        P = [[ZERO] * 3 for _ in range(3)]
        P[i][i] = ONE
        std.append(key(P))
    bases = [frozenset(std)]
    for d in SIGNS:
        B = []
        for P in projs:
            Q = [[K.scal(Fr(d[i] * d[j]), P[i][j]) for j in range(3)] for i in range(3)]
            B.append(key(Q))
        bases.append(frozenset(B))
    distinct = []
    for B in bases:
        assert len(B) == 3
        if B not in distinct:
            distinct.append(B)
    return distinct


def real_up_to_phases(seed, tol=1e-9):
    """Is the seed U equal to D1 R D2 with D1, D2 diagonal phases and R real?
    For U with no zero entries this holds iff every 2x2 'Bargmann 4-cycle'
    U_ik U_jl conj(U_il) conj(U_jk) is real.  Returns None when U has zeros."""
    U = [[complex(*z) for z in row] for row in seed['matrix']]
    if any(abs(U[i][j]) < tol for i in range(3) for j in range(3)):
        return None
    for i, j in combinations(range(3), 2):
        for k, l in combinations(range(3), 2):
            b = U[i][k] * U[j][l] * U[i][l].conjugate() * U[j][k].conjugate()
            if abs(b.imag) > 1e-9:
                return False
    return True


# ------------------------------------------------------------------ main check
def check_one(name, cert, seeds):
    fam, rest = name.split(':')[0], name.split(':')[1]
    assert rest == 'S5'
    if fam.startswith('eis'):
        d, sf = 3, 'eis'
    elif fam.startswith('gauss'):
        d, sf = 1, 'gauss'
    else:
        raise ValueError(name)
    kk, idx = fam[len(sf):].split('_')
    kk, idx = int(kk), int(idx)
    seed = seeds[sf][idx]
    out = {'name': name, 'family': sf, 'k': kk, 'seed_index': idx}
    assert seed['k'] == kk, (name, seed['k'])
    expected_field = 'Q(omega)' if d == 3 else 'Q(i)'
    assert cert['field'] == expected_field, (name, cert['field'])
    K = Field(d)

    # rebuilt configuration
    projs, maxres = seed_projectors(K, seed)
    out['seed_round_residual'] = maxres
    assert maxres < 1e-8, (name, maxres)
    cfg_bases = s5_bases(K, projs)
    out['n_distinct_bases'] = len(cfg_bases)
    out['seed_real_up_to_phases'] = real_up_to_phases(seed)

    # ring bases of the certificate
    rb = [[[K.from_tau(p, q) for p, q in v] for v in B] for B in cert['ring_bases']]
    ring_keys = []
    for B in rb:
        assert len(B) == 3
        for i in range(3):
            assert sum(K.norm(x) for x in B[i]) != 0
            for j in range(i + 1, 3):
                ip = sum_(K, [K.mul(K.conj(B[i][t]), B[j][t]) for t in range(3)])
                assert K.is_zero(ip), (name, 'ring basis not orthogonal')
        Ps = [projector(K, v) for v in B]
        S = [[sum_(K, [P[i][j] for P in Ps]) for j in range(3)] for i in range(3)]
        I3 = identity()
        assert all(S[i][j] == I3[i][j] for i in range(3) for j in range(3))
        ring_keys.append(frozenset(key(P) for P in Ps))
    # exact bijection ring bases <-> distinct configuration bases
    bij = (len(ring_keys) == len(cfg_bases) and len(set(ring_keys)) == len(ring_keys)
           and set(ring_keys) == set(cfg_bases))
    out['bijection_exact'] = bij
    if not bij:
        # try the conjugate embedding of the whole configuration (W is conj-invariant)
        conjk = [frozenset(tuple(K.conj(z) for z in kk_) for kk_ in B) for B in ring_keys]
        out['bijection_exact_conjugate'] = (len(conjk) == len(cfg_bases) and set(conjk) == set(cfg_bases))

    # certificate
    words, Hs = cert['words'], cert['H']
    assert len(words) == len(Hs) and len(words) > 0
    m = len(rb)
    Ssum = [[ZERO] * 3 for _ in range(3)]
    min_minor = None
    Q_of = {}
    for x in range(m):
        for o in range(3):
            P = projector(K, rb[x][o])
            Q_of[(x, o)] = [[K.sub(ONE if i == j else ZERO, P[i][j]) for j in range(3)] for i in range(3)]
    words_seen = set()
    for w, Hraw in zip(words, Hs):
        assert len(w) == m and all(o in (0, 1, 2) for o in w), (name, w)
        words_seen.add(tuple(w))
        H = [[K.from_tau(p, q) for p, q in row] for row in Hraw]
        assert is_hermitian(K, H), (name, 'H not Hermitian')
        for x, o in enumerate(w):
            Q = Q_of[(x, o)]
            M = mat_mul(K, mat_mul(K, Q, H), Q)
            ok, mn = psd_all_minors(K, M)
            assert ok, (name, w, x, float(mn))
            min_minor = mn if min_minor is None else min(min_minor, mn)
        for i in range(3):
            for j in range(3):
                Ssum[i][j] = K.sub(Ssum[i][j], H[i][j])
    out['n_words'] = len(words)
    out['n_distinct_words'] = len(words_seen)
    out['min_plane_minor'] = float(min_minor)
    out['neg_sum_PD_sylvester'] = posdef_sylvester(K, Ssum)
    okl, piv = posdef_ldl(K, Ssum)
    out['neg_sum_PD_ldl'] = okl
    out['ldl_pivots'] = [float(p) for p in piv if p is not None]
    out['certificate_valid'] = out['neg_sum_PD_sylvester'] and okl
    out['VERIFIED'] = bool(out['certificate_valid'] and (bij or out.get('bijection_exact_conjugate')))
    return out


def main():
    assert selftest()
    certs = json.load(open(os.path.join(DATA, 'wcert_complex.json')))
    seeds = {'eis': json.load(open(os.path.join(DATA, 'seeds_eis21.json'))),
             'gauss': json.load(open(os.path.join(DATA, 'seeds_gauss26.json')))}
    res = []
    fails = []
    for name in sorted(certs):
        c = certs[name]
        if not c.get('ok'):
            fails.append((name, 'not marked ok'))
            continue
        try:
            r = check_one(name, c, seeds)
        except AssertionError as e:
            r = {'name': name, 'VERIFIED': False, 'error': repr(e)}
        res.append(r)
        if not r['VERIFIED']:
            fails.append((name, r.get('error', 'bijection/PD failure')))
        print(name, 'VERIFIED' if r['VERIFIED'] else 'FAIL', r.get('n_distinct_bases'), r.get('n_words'),
              r.get('seed_real_up_to_phases'), flush=True)
    summ = {
        'n_certs_in_file': len(certs),
        'n_verified': sum(1 for r in res if r['VERIFIED']),
        'n_eis_verified': sum(1 for r in res if r['VERIFIED'] and r['family'] == 'eis'),
        'n_gauss_verified': sum(1 for r in res if r['VERIFIED'] and r['family'] == 'gauss'),
        'n_with_coinciding_copies': sum(1 for r in res if r.get('n_distinct_bases', 5) < 5),
        'distinct_bases_hist': {str(b): sum(1 for r in res if r.get('n_distinct_bases') == b) for b in range(1, 6)},
        'n_bijection_exact_direct': sum(1 for r in res if r.get('bijection_exact')),
        'n_seed_real_up_to_phases_true': sum(1 for r in res if r.get('seed_real_up_to_phases') is True),
        'n_seed_with_zero_entries': sum(1 for r in res if r.get('seed_real_up_to_phases') is None),
        'max_seed_round_residual': max(r.get('seed_round_residual', 0) for r in res),
        'failures': fails,
    }
    print(json.dumps(summ, indent=1))
    json.dump({'summary': summ, 'per_config': res}, open(os.path.join(HERE, 'indep_results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
