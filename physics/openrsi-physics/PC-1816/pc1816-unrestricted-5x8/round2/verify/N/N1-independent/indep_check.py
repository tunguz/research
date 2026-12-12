#!/usr/bin/env python3
"""Independent exact re-check of track N's W-emptiness certificates (claim N1).

Written from scratch (does not import or copy track N's code).  Standard
library only; all arithmetic is exact (Python ints / Fractions).

Number field: everything lives in Q(sqrt3)(i) = Q(zeta12).  An element is a
4-tuple (p, q, r, s) meaning (p + q*sqrt3) + i*(r + s*sqrt3).
  * Q(omega) (e57): p + q*omega with omega = exp(2 pi i/3) = -1/2 + i sqrt3/2
    becomes (p - q/2, 0, 0, q/2).  (Both omega and its conjugate are tried via
    the two ray conventions below; W-emptiness is invariant under complex
    conjugation of all rays, so either passing convention proves the claim.)
  * Q(i): p + q*i becomes (p, 0, q, 0).

Libraries are rebuilt exactly from the definitions in round one's
search/library_sweep.py: rays = nonzero vectors of product(vals, repeat=3)
deduplicated up to scalars (exact 2x2-minor test), keeping first occurrence;
bases = triples i<j<k of pairwise orthogonal rays (exact), lexicographic.

Certificate check, for each entry (lib, idx, words, H):
  (0) H_j Hermitian (exact).
  (A) for every word w_j and every ray a of w_j: the 2x2 compression of H_j to
      a^perp (basis conj(a) x e_k, conj(a) x e_l with a_m != 0) is PSD
      (diagonals >= 0, det >= 0).
  (B) independently: Q = P H_j P with P = |a|^2 I - a a^dag has all 7 principal
      minors >= 0 (and det Q = 0 as a sanity check).
  (S) S = -(sum_j H_j) (exact Fractions) has leading principal minors > 0, and
      also all principal minors > 0.
Ray convention: 'u' uses the library vectors, 'conj' their complex conjugates.
"""
import itertools
import json
import sys
import time
from fractions import Fraction
from math import gcd

# ---------------------------------------------------------------- arithmetic

def mul(x, y):
    p, q, r, s = x
    P, Q, R, S = y
    return (p * P + 3 * q * Q - r * R - 3 * s * S,
            p * Q + q * P - r * S - s * R,
            p * R + 3 * q * S + r * P + 3 * s * Q,
            p * S + q * R + r * Q + s * P)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def cj(x):
    return (x[0], x[1], -x[2], -x[3])


def iszero(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0


ZERO = (0, 0, 0, 0)


def sign_real(x):
    """Sign of a REAL element p + q sqrt3 (asserts imaginary part is 0)."""
    p, q, r, s = x
    if r != 0 or s != 0:
        raise ValueError('not real: %r' % (x,))
    if p >= 0 and q >= 0:
        return 0 if (p == 0 and q == 0) else 1
    if p <= 0 and q <= 0:
        return -1
    # opposite signs; sqrt3 irrational so p^2 != 3 q^2 unless both zero
    if p > 0:  # q < 0
        return 1 if p * p > 3 * q * q else -1
    return 1 if 3 * q * q > p * p else -1  # p < 0 < q


def dot_h(u, v):
    """sum conj(u_i) v_i"""
    t = ZERO
    for a, b in zip(u, v):
        t = add(t, mul(cj(a), b))
    return t


def matvec(H, v):
    return [add(add(mul(H[i][0], v[0]), mul(H[i][1], v[1])), mul(H[i][2], v[2])) for i in range(3)]


def matmul(A, B):
    return [[add(add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])), mul(A[i][2], B[2][j]))
             for j in range(3)] for i in range(3)]


def det2(a, b, c, d):
    return sub(mul(a, d), mul(b, c))


def det3(M):
    t1 = mul(M[0][0], det2(M[1][1], M[1][2], M[2][1], M[2][2]))
    t2 = mul(M[0][1], det2(M[1][0], M[1][2], M[2][0], M[2][2]))
    t3 = mul(M[0][2], det2(M[1][0], M[1][1], M[2][0], M[2][1]))
    return add(sub(t1, t2), t3)


# ------------------------------------------------------------------ libraries
# entries scaled by 2 so that all coordinates are integers (rays are lines,
# so a common scalar is irrelevant).

def sixth_roots_x2():
    # exp(2 pi i k/6), k=0..5, times 2: cos*2 in {2,1,-1,-2,-1,1}, sin*2 = sqrt3*{0,1,1,0,-1,-1}
    cos2 = [2, 1, -1, -2, -1, 1]
    sin2s3 = [0, 1, 1, 0, -1, -1]
    return [(cos2[k], 0, 0, sin2s3[k]) for k in range(6)]


def twelfth_roots_x2():
    # 2*cos(k pi/6) = (a + b sqrt3), 2*sin(k pi/6) = (c + d sqrt3)
    c = {0: (2, 0), 1: (0, 1), 2: (1, 0), 3: (0, 0), 4: (-1, 0), 5: (0, -1),
         6: (-2, 0), 7: (0, -1), 8: (-1, 0), 9: (0, 0), 10: (1, 0), 11: (0, 1)}
    s = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (2, 0), 4: (0, 1), 5: (1, 0),
         6: (0, 0), 7: (-1, 0), 8: (0, -1), 9: (-2, 0), 10: (0, -1), 11: (-1, 0)}
    return [(c[k][0], c[k][1], s[k][0], s[k][1]) for k in range(12)]


def library_vals(name):
    if name == 'e57':
        return [ZERO] + sixth_roots_x2()
    if name == 'u12':
        return [ZERO] + twelfth_roots_x2()
    if name == 'gauss2':
        g = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
        return [(int(z.real) if isinstance(z, complex) else z, 0, int(z.imag) if isinstance(z, complex) else 0, 0)
                for z in g]
    if name == 'real2':
        return [(v, 0, 0, 0) for v in [0, 1, -1, 2, -2]]
    raise KeyError(name)


def proportional(u, v):
    for i in range(3):
        for j in range(i + 1, 3):
            if not iszero(sub(mul(u[i], v[j]), mul(u[j], v[i]))):
                return False
    return True


def build_library(name):
    vals = library_vals(name)
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = list(v)
        if all(iszero(x) for x in v):
            continue
        if not any(proportional(v, r) for r in rays):
            rays.append(v)
    n = len(rays)
    orth = [[iszero(dot_h(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, bases


# ------------------------------------------------------------ certificate parse

def parse_entry(e, field):
    """Return the entry as a Fraction 4-tuple."""
    a = Fraction(e[0])
    b = Fraction(e[1])
    if field == 'omega':
        return (a - b / 2, Fraction(0), Fraction(0), b / 2)
    if field == 'i':
        return (a, Fraction(0), b, Fraction(0))
    raise KeyError(field)


def lcm(a, b):
    return a * b // gcd(a, b)


def to_int_matrix(Hf):
    D = 1
    for row in Hf:
        for x in row:
            for c in x:
                D = lcm(D, c.denominator)
    Hi = [[tuple(int(c * D) for c in x) for x in row] for row in Hf]
    for row, rowf in zip(Hi, Hf):
        for x, xf in zip(row, rowf):
            for c, cf in zip(x, xf):
                assert Fraction(c) == cf * D
    return Hi, D


# ------------------------------------------------------------------- checks

def cross_with_e(c, k):
    if k == 0:
        return [ZERO, c[2], neg(c[1])]
    if k == 1:
        return [neg(c[2]), ZERO, c[0]]
    return [c[1], neg(c[0]), ZERO]


def check_A(H, a):
    """2x2 compression of H to a^perp is PSD."""
    c = [cj(x) for x in a]
    m = next(t for t in range(3) if not iszero(a[t]))
    k, l = [t for t in range(3) if t != m]
    vk = cross_with_e(c, k)
    vl = cross_with_e(c, l)
    # sanity: vk, vl in a^perp: a^dag v = sum conj(a_i) v_i = 0
    assert iszero(dot_h(a, vk)) and iszero(dot_h(a, vl))
    Hvk = matvec(H, vk)
    Hvl = matvec(H, vl)
    M00 = dot_h(vk, Hvk)
    M11 = dot_h(vl, Hvl)
    M01 = dot_h(vk, Hvl)
    det = sub(mul(M00, M11), mul(M01, cj(M01)))
    s0, s1, sd = sign_real(M00), sign_real(M11), sign_real(det)
    return s0 >= 0 and s1 >= 0 and sd >= 0


def check_B(H, a):
    """Q = P H P (P = |a|^2 I - a a^dag) has all principal minors >= 0."""
    n = dot_h(a, a)
    P = [[sub(n if i == j else ZERO, mul(a[i], cj(a[j]))) for j in range(3)] for i in range(3)]
    Q = matmul(matmul(P, H), P)
    ok = True
    for i in range(3):
        ok = ok and sign_real(Q[i][i]) >= 0
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = sub(mul(Q[i][i], Q[j][j]), mul(Q[i][j], Q[j][i]))
        ok = ok and sign_real(d) >= 0
    d3 = det3(Q)
    if not iszero(d3):
        raise AssertionError('det(PHP) != 0')
    return ok


def check_hermitian(H):
    for i in range(3):
        for j in range(3):
            if H[i][j] != cj(H[j][i]):
                return False
    return True


def check_sum_pd(Hs):
    """S = -(sum H) positive definite (exact Fractions)."""
    S = [[(Fraction(0),) * 4 for _ in range(3)] for _ in range(3)]
    for H in Hs:
        S = [[add(S[i][j], H[i][j]) for j in range(3)] for i in range(3)]
    S = [[neg(S[i][j]) for j in range(3)] for i in range(3)]
    lead = [sign_real(S[0][0]),
            sign_real(sub(mul(S[0][0], S[1][1]), mul(S[0][1], S[1][0]))),
            sign_real(det3(S))]
    allm = [sign_real(S[i][i]) for i in range(3)] + \
           [sign_real(sub(mul(S[i][i], S[j][j]), mul(S[i][j], S[j][i]))) for i, j in ((0, 1), (0, 2), (1, 2))] + \
           [lead[2]]
    return all(x > 0 for x in lead), all(x > 0 for x in allm), S


def main():
    certfile = sys.argv[1]
    outfile = sys.argv[2]
    part = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    nparts = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    t0 = time.time()
    data = json.load(open(certfile))
    certs = data['certificates']
    libs = {}
    for name in ('e57', 'u12', 'gauss2', 'real2'):
        libs[name] = build_library(name)
        print('library', name, 'rays', len(libs[name][0]), 'bases', len(libs[name][1]),
              '%.1fs' % (time.time() - t0), flush=True)
    results = []
    for ci, c in enumerate(certs):
        if ci % nparts != part:
            continue
        lib = c['lib']
        idx = c['idx']
        field = 'omega' if lib == 'e57' else 'i'
        rays, bases = libs[lib]
        rec = {'i': ci, 'lib': lib, 'idx': idx, 'nwords': len(c['words'])}
        Hf = [[[parse_entry(e, field) for e in row] for row in H] for H in c['H']]
        rec['hermitian'] = all(check_hermitian(H) for H in Hf)
        rec['words_ok'] = (len(c['words']) == len(c['H']) and
                           all(len(w) == len(idx) and all(o in (0, 1, 2) for o in w) for w in c['words']))
        rec['idx_ok'] = (len(set(idx)) == len(idx) and all(0 <= b < len(bases) for b in idx))
        lead_ok, all_ok, S = check_sum_pd(Hf)
        rec['sum_pd_leading'] = lead_ok
        rec['sum_pd_allminors'] = all_ok
        Hi = [to_int_matrix(H)[0] for H in Hf]
        for conv in ('u', 'conj'):
            okA = okB = True
            for w, H in zip(c['words'], Hi):
                for k, o in enumerate(w):
                    u = rays[bases[idx[k]][o]]
                    a = u if conv == 'u' else [cj(x) for x in u]
                    if okA and not check_A(H, a):
                        okA = False
                    if okB and not check_B(H, a):
                        okB = False
                if not okA and not okB:
                    break
            rec['A_' + conv] = okA
            rec['B_' + conv] = okB
        rec['valid'] = (rec['hermitian'] and rec['words_ok'] and rec['idx_ok'] and lead_ok and all_ok and
                        ((rec['A_u'] and rec['B_u']) or (rec['A_conj'] and rec['B_conj'])))
        results.append(rec)
        if len(results) % 200 == 0:
            print('checked', len(results), 'valid', sum(r['valid'] for r in results),
                  '%.1fs' % (time.time() - t0), flush=True)
    json.dump({'certfile': certfile, 'part': part, 'nparts': nparts, 'results': results,
               'elapsed_s': time.time() - t0}, open(outfile, 'w'))
    print('done part', part, 'checked', len(results), 'valid', sum(r['valid'] for r in results),
          'A_u', sum(r['A_u'] for r in results), 'A_conj', sum(r['A_conj'] for r in results),
          'B_u', sum(r['B_u'] for r in results), 'B_conj', sum(r['B_conj'] for r in results),
          '%.1fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
