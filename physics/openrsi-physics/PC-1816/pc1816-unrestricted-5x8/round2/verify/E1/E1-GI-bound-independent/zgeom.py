#!/usr/bin/env python3
"""Independent exact geometry for the E1-GI-bound re-check (written from scratch).

Arithmetic: Eisenstein integers Z[zeta], zeta = exp(i pi/3), stored as integer
pairs (a, b) meaning a + b*zeta, with zeta^2 = zeta - 1.  conj(zeta) = 1 - zeta.
An element is real iff b == 0 (then it is the integer a).  |a + b zeta|^2 = a^2+ab+b^2.
sqrt(-3) = 2*zeta - 1, so p + q*sqrt(-3) = (p - q) + 2q*zeta.

Model (G = I).  Rays: 18 vectors a (one per Alice outcome).  A Bob outcome F
annihilates ray a iff F a = 0.  If F != 0 annihilates a ray of every word of T,
let K be the set of rays it annihilates: if K contains two non-parallel rays then
range(F) is the common perpendicular line (a 'line' generator, hit by all words
of T); otherwise all rays of K are parallel to one ray a contained (up to
parallelism) in every word of T and F is PSD on a^perp (a 'plane' generator).
So one Bob setting excluding T at G forces G in cone(E(T)).  A Hermitian H with
Tr H < 0, v^dag H v >= 0 on eligible lines and H|a^perp PSD on eligible planes
proves I not in cone(E(T)).  Alternatively, if all eligible generators live in
one 2-dim subspace, I (full rank) is not in the cone.
"""
import itertools

ZERO = (0, 0)
ONE = (1, 0)
ZETA_POW = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]  # zeta^k, k=0..5


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zneg(x):
    return (-x[0], -x[1])


def zmul(x, y):
    a1, b1 = x
    a2, b2 = y
    return (a1 * a2 - b1 * b2, a1 * b2 + a2 * b1 + b1 * b2)


def zconj(x):
    a, b = x
    return (a + b, -b)


def znorm(x):
    a, b = x
    return a * a + a * b + b * b


def from_sqrtm3(p, q):
    return (p - q, 2 * q)


# self-test of the arithmetic
for _k in range(6):
    assert zmul(ZETA_POW[_k], (0, 1)) == ZETA_POW[(_k + 1) % 6]
    assert zmul(ZETA_POW[_k], zconj(ZETA_POW[_k])) == ONE
assert zmul(from_sqrtm3(0, 1), from_sqrtm3(0, 1)) == (-3, 0)


def vconj(v):
    return tuple(zconj(t) for t in v)


def cross(u, v):
    """bilinear cross product"""
    return (zsub(zmul(u[1], v[2]), zmul(u[2], v[1])),
            zsub(zmul(u[2], v[0]), zmul(u[0], v[2])),
            zsub(zmul(u[0], v[1]), zmul(u[1], v[0])))


def bdot(u, v):
    s = ZERO
    for i in range(3):
        s = zadd(s, zmul(u[i], v[i]))
    return s


def hip(u, v):
    """Hermitian inner product sum conj(u_i) v_i"""
    s = ZERO
    for i in range(3):
        s = zadd(s, zmul(zconj(u[i]), v[i]))
    return s


def is_zero_vec(v):
    return all(t == ZERO for t in v)


def parallel(u, v):
    return is_zero_vec(cross(u, v))


def perp_line(a, b):
    """vector v with hip(a,v) = hip(b,v) = 0"""
    return cross(vconj(a), vconj(b))


def plane_basis(a):
    """two independent vectors spanning a^perp (Hermitian)"""
    E = [((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0))]
    cands = [cross(vconj(a), e) for e in E]
    cands = [c for c in cands if not is_zero_vec(c)]
    for c in cands:
        assert hip(a, c) == ZERO
    for i in range(len(cands)):
        for j in range(i + 1, len(cands)):
            if not parallel(cands[i], cands[j]):
                return cands[i], cands[j]
    raise ValueError('no plane basis')


def herm_from_cert(h):
    """[h00,h11,h22,x01,y01,x02,y02,x12,y12]; H_ij = x + y sqrt(-3) for i<j."""
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = [int(t) for t in h]
    o01 = from_sqrtm3(x01, y01)
    o02 = from_sqrtm3(x02, y02)
    o12 = from_sqrtm3(x12, y12)
    H = [[(h00, 0), o01, o02],
         [zconj(o01), (h11, 0), o12],
         [zconj(o02), zconj(o12), (h22, 0)]]
    return H


def herm_conj(H):
    return [[zconj(H[i][j]) for j in range(3)] for i in range(3)]


def sform(H, u, v):
    """u^dag H v"""
    s = ZERO
    for i in range(3):
        cu = zconj(u[i])
        if cu == ZERO:
            continue
        for j in range(3):
            if v[j] == ZERO or H[i][j] == ZERO:
                continue
            s = zadd(s, zmul(cu, zmul(H[i][j], v[j])))
    return s


def line_ok(H, v):
    q = sform(H, v, v)
    assert q[1] == 0, 'quadratic form not real'
    return q[0] >= 0


def plane_ok(H, p, q):
    m11 = sform(H, p, p)
    m22 = sform(H, q, q)
    m12 = sform(H, p, q)
    assert m11[1] == 0 and m22[1] == 0
    return m11[0] >= 0 and m22[0] >= 0 and m11[0] * m22[0] - znorm(m12) >= 0


def trace(H):
    t = H[0][0][0] + H[1][1][0] + H[2][2][0]
    return t


# ---------------------------------------------------------------- library

def e57_library():
    """Same order as search/library_sweep.py: product over [0] + zeta^k (k=0..5),
    skip zero, keep first occurrence of each ray; bases = orthogonal triples i<j<k."""
    vals = [ZERO] + ZETA_POW
    rays = []
    for v in itertools.product(vals, repeat=3):
        if is_zero_vec(v):
            continue
        if any(parallel(v, r) for r in rays):
            continue
        rays.append(tuple(v))
    n = len(rays)
    O = [[hip(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i][j]:
                continue
            for k in range(j + 1, n):
                if O[i][k] and O[j][k]:
                    bases.append((i, j, k))
    return rays, bases


def rays_from_exponents(bases_exp):
    """bases given as lists of three exponent triples (k0,k1,k2) -> zeta^k entries"""
    out = []
    for B in bases_exp:
        for e in B:
            out.append(tuple(ZETA_POW[k % 6] for k in e))
    return out


class Config:
    def __init__(self, rays18):
        assert len(rays18) == 18
        self.rays = [tuple(r) for r in rays18]
        R = self.rays
        # orthonormality inside each basis
        for x in range(6):
            for o1 in range(3):
                for o2 in range(o1 + 1, 3):
                    assert hip(R[3 * x + o1], R[3 * x + o2]) == ZERO, 'basis not orthogonal'
        self.par = [[parallel(R[i], R[j]) for j in range(18)] for i in range(18)]
        self.n_parallel_pairs = sum(1 for i in range(18) for j in range(i + 1, 18) if self.par[i][j])
        self.cross_orth = sum(1 for i in range(18) for j in range(18)
                              if i // 3 != j // 3 and hip(R[i], R[j]) == ZERO) // 2
        # lines: common perpendicular of every pair of non-parallel rays
        lines = []
        for i in range(18):
            for j in range(i + 1, 18):
                if self.par[i][j]:
                    continue
                v = perp_line(R[i], R[j])
                assert not is_zero_vec(v)
                if any(parallel(v, w) for w in lines):
                    continue
                lines.append(v)
        self.lines = lines
        self.line_inc = []
        for v in lines:
            inc = frozenset(r for r in range(18) if hip(R[r], v) == ZERO)
            assert len(inc) >= 2
            self.line_inc.append(inc)
        self.planes = [plane_basis(R[r]) for r in range(18)]
        self.ngen = len(lines) + 18
        self.nlines = len(lines)

    def word_rays(self, w):
        return [3 * x + w[x] for x in range(6)]

    def gamma_word(self, w):
        """bitmask of generators eligible for the single word w"""
        rw = self.word_rays(w)
        m = 0
        for li, inc in enumerate(self.line_inc):
            if any(r in inc for r in rw):
                m |= 1 << li
        for r in range(18):
            if any(self.par[r][s] or r == s for s in rw):
                m |= 1 << (self.nlines + r)
        return m

    def ok_mask(self, H):
        m = 0
        for li, v in enumerate(self.lines):
            if line_ok(H, v):
                m |= 1 << li
        for r in range(18):
            p, q = self.planes[r]
            if plane_ok(H, p, q):
                m |= 1 << (self.nlines + r)
        return m

    def gen_vectors(self, mask):
        vecs = []
        for li in range(self.nlines):
            if mask >> li & 1:
                vecs.append(self.lines[li])
        for r in range(18):
            if mask >> (self.nlines + r) & 1:
                vecs.extend(self.planes[r])
        return vecs

    def rank_le2(self, mask):
        """True iff all eligible generator vectors lie in a common 2-dim subspace"""
        vecs = self.gen_vectors(mask)
        if not vecs:
            return True
        p = vecs[0]
        q = None
        for v in vecs[1:]:
            if not parallel(p, v):
                q = v
                break
        if q is None:
            return True
        n = cross(p, q)
        return all(bdot(n, v) == ZERO for v in vecs)
