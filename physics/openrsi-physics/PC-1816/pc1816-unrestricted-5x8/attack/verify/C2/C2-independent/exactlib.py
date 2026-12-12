"""Independent exact tools for re-checking claim C2 (dead Alice words at G = I).

Written from scratch for the verification; it does NOT import the track's code.
  * Q: exact arithmetic in the quadratic field Q(sqrt d), d = -3 (E57) or d = -1
    (gauss2 / real2); an element is a + b*sqrt(d) with rational a, b.
    (The track used the basis p + q*omega; this file uses a + b*sqrt(-3).)
  * build(name): exact re-derivation of the ray library and its orthonormal
    bases with the SAME enumeration order as search/library_sweep.py
    (itertools.product over the value list, first occurrence of each ray kept,
    bases = orthogonal triples i<j<k in lexicographic order).
  * check_cert(H, rays): basis-free exact test of the Farkas certificate:
    H Hermitian, tr H < 0, and for every ray r the 3x3 matrix
    M = P H P with P = (r^dag r) I - r r^dag has all principal minors >= 0
    (=> H restricted to r^perp is PSD).
Lemma: if such H exists then I is not a sum of PSD matrices supported on the
planes r_x^perp, i.e. no Bob POVM excludes the word (each POVM element must be
supported on some r_x^perp).  Deadness is invariant under complex conjugation
of all rays and under unitary/antiunitary maps.
"""
import itertools
from fractions import Fraction as Fr

import numpy as np


class Q:
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a, b=0, d=-1):
        self.a = a if isinstance(a, Fr) else Fr(a)
        self.b = b if isinstance(b, Fr) else Fr(b)
        self.d = d

    def __add__(s, o):
        assert s.d == o.d
        return Q(s.a + o.a, s.b + o.b, s.d)

    def __sub__(s, o):
        assert s.d == o.d
        return Q(s.a - o.a, s.b - o.b, s.d)

    def __neg__(s):
        return Q(-s.a, -s.b, s.d)

    def __mul__(s, o):
        assert s.d == o.d
        return Q(s.a * o.a + s.d * s.b * o.b, s.a * o.b + s.b * o.a, s.d)

    def conj(s):
        return Q(s.a, -s.b, s.d)

    def norm(s):            # |z|^2, rational
        return s.a * s.a - s.d * s.b * s.b

    def inv(s):
        n = s.norm()
        return Q(s.a / n, -s.b / n, s.d)

    def iszero(s):
        return s.a == 0 and s.b == 0

    def __eq__(s, o):
        return s.d == o.d and s.a == o.a and s.b == o.b

    def __hash__(s):
        return hash((s.a, s.b, s.d))

    def to_c(s):
        return complex(float(s.a), float(s.b) * (-s.d) ** 0.5)

    def key(s):
        return (s.a, s.b)


def lib_vals(name):
    if name == 'e57':
        d = -3
        h = Fr(1, 2)
        # 0, then exp(2 pi i k/6), k = 0..5  (same order as library_sweep)
        vals = [Q(0, 0, d), Q(1, 0, d), Q(h, h, d), Q(-h, h, d), Q(-1, 0, d), Q(-h, -h, d), Q(h, -h, d)]
        roots = vals[1:]
    elif name == 'gauss2':
        d = -1
        vals = [Q(x, y, d) for (x, y) in [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
                                          (1, 1), (1, -1), (-1, 1), (-1, -1)]]
        roots = [Q(1, 0, d), Q(0, 1, d), Q(-1, 0, d), Q(0, -1, d)]
    elif name == 'real2':
        d = -1
        vals = [Q(x, 0, d) for x in [0, 1, -1, 2, -2]]
        roots = [Q(1, 0, d), Q(-1, 0, d)]
    else:
        raise ValueError(name)
    return d, vals, roots


def canon_key(v):
    k = next(i for i in range(3) if not v[i].iszero())
    iv = v[k].inv()
    return tuple((x * iv).key() for x in v)


def herm(u, v):
    s = u[0].conj() * v[0]
    for i in (1, 2):
        s = s + u[i].conj() * v[i]
    return s


class Lib:
    def __init__(self, name):
        self.name = name
        d, vals, roots = lib_vals(name)
        self.d, self.roots = d, roots
        rays, keys = [], {}
        for v in itertools.product(vals, repeat=3):
            if all(x.iszero() for x in v):
                continue
            k = canon_key(v)
            if k in keys:
                continue
            keys[k] = len(rays)
            rays.append(tuple(v))
        self.rays, self.keys = rays, keys
        n = len(rays)
        orth = [[herm(rays[i], rays[j]).iszero() for j in range(n)] for i in range(n)]
        bases = []
        for i in range(n):
            for j in range(i + 1, n):
                if not orth[i][j]:
                    continue
                for k in range(j + 1, n):
                    if orth[i][k] and orth[j][k]:
                        bases.append((i, j, k))
        self.bases = bases
        self.orth = orth

    def ray_c(self, i):
        v = np.array([x.to_c() for x in self.rays[i]])
        return v / np.linalg.norm(v)

    def group_base_perms(self):
        """Monomial (anti)unitaries: permutation, phases from the root group on
        coordinates 2,3, optional complex conjugation; their action on bases."""
        bidx = {tuple(sorted(b)): j for j, b in enumerate(self.bases)}
        perms = set()
        for P in itertools.permutations(range(3)):
            for a in self.roots:
                for b in self.roots:
                    for cj in (False, True):
                        img = []
                        ok = True
                        for v in self.rays:
                            w = [v[P[0]], v[P[1]], v[P[2]]]
                            if cj:
                                w = [x.conj() for x in w]
                            w = [w[0], a * w[1], b * w[2]]
                            k = canon_key(w)
                            if k not in self.keys:
                                ok = False
                                break
                            img.append(self.keys[k])
                        if not ok:
                            continue
                        bp = tuple(bidx[tuple(sorted(img[i] for i in B))] for B in self.bases)
                        perms.add(bp)
        return sorted(perms)


def matmul(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3)] for i in range(3)]


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def check_cert(H, rays, d):
    """Exact check. Returns (True, trace) or (False, reason)."""
    for i in range(3):
        for j in range(3):
            if not (H[j][i] == H[i][j].conj()):
                return False, 'H not Hermitian'
    tr = H[0][0] + H[1][1] + H[2][2]
    if tr.b != 0:
        return False, 'trace not real'
    if not tr.a < 0:
        return False, 'trace >= 0'
    zero = Q(0, 0, d)
    for r in rays:
        nr = r[0].norm() + r[1].norm() + r[2].norm()
        P = [[(Q(nr, 0, d) if i == j else zero) - r[i] * r[j].conj() for j in range(3)] for i in range(3)]
        # P r = 0 exactly
        for i in range(3):
            s = P[i][0] * r[0] + P[i][1] * r[1] + P[i][2] * r[2]
            if not s.iszero():
                return False, 'projector check failed'
        M = matmul(matmul(P, H), P)
        for i in range(3):
            if M[i][i].b != 0:
                return False, 'diag not real'
            if M[i][i].a < 0:
                return False, 'negative 1x1 minor'
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            m2 = M[i][i] * M[j][j] - M[i][j] * M[j][i]
            if m2.b != 0:
                return False, '2x2 minor not real'
            if m2.a < 0:
                return False, 'negative 2x2 minor'
        m3 = det3(M)
        if m3.b != 0 or m3.a < 0:
            return False, 'bad 3x3 minor'
    return True, tr.a


def H_from_track(Hs, lib):
    """Track's H: entries [p, q] meaning p + q*omega (e57, omega = exp(2 pi i/3))
    or p + q*i (gauss2/real2).  Convert to Q(sqrt d)."""
    d = -3 if lib == 'e57' else -1
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            p, q = Fr(Hs[i][j][0]), Fr(Hs[i][j][1])
            if lib == 'e57':
                H[i][j] = Q(p - q / 2, q / 2, d)      # omega = -1/2 + (1/2) sqrt(-3)
            else:
                H[i][j] = Q(p, q, d)
    return H
