"""Independent re-implementation (C5 verification) for the real analogue
configuration at the maximally entangled state (G = I).  Exact integer data;
numerical SDP only as a search oracle, exact rational certificates for proofs."""
import itertools, math
from fractions import Fraction as Fr
import numpy as np

O = [[1, 2, 2], [2, 1, -2], [2, -2, 1]]

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def prim(v):
    g = math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    v = tuple(x//g for x in v)
    for x in v:
        if x != 0:
            if x < 0:
                v = tuple(-y for y in v)
            break
    return v

def copy_basis(d):
    DO = [[d[i]*O[i][j] for j in range(3)] for i in range(3)]
    return [prim(tuple(DO[i][j] for i in range(3))) for j in range(3)]

COPIES = [(1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1)]
STD = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

def real_analogue(std=True, copies=COPIES):
    bases = [list(STD)] if std else []
    bases += [copy_basis(d) for d in copies]
    return bases

class Cfg:
    def __init__(self, bases):
        self.bases = bases
        self.m = len(bases)
        for B in bases:
            for i in range(3):
                for j in range(i+1, 3):
                    assert dot(B[i], B[j]) == 0
        self.rays = [(x, i, bases[x][i]) for x in range(self.m) for i in range(3)]
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        self.FULL = (1 << self.nw) - 1
        # C[x][i] = mask of words with w_x = i
        self.C = [[0]*3 for _ in range(self.m)]
        for k, w in enumerate(self.words):
            for x in range(self.m):
                self.C[x][w[x]] |= 1 << k
        # special lines
        S = set()
        for (r1, r2) in itertools.combinations(self.rays, 2):
            c = cross(r1[2], r2[2])
            if c != (0, 0, 0):
                S.add(prim(c))
        self.lines = sorted(S)
        self.Rl = [self.R(L) for L in self.lines]
        self.Hl = [self.Hv(L) for L in self.lines]
        # planes: one per ray
        self.planes = []
        for (x, i, a) in self.rays:
            u, v = plane_basis(a)
            self.planes.append((x, i, a, u, v))
        self.Hp = [self.C[x][i] for (x, i, a, u, v) in self.planes]

    def R(self, v):
        return [(x, i) for (x, i, a) in self.rays if dot(a, v) == 0]

    def Hv(self, v):
        m = 0
        for (x, i) in self.R(v):
            m |= self.C[x][i]
        return m

def plane_basis(a):
    # integer basis of a^perp
    cands = [cross(a, e) for e in STD]
    cands = [c for c in cands if c != (0, 0, 0)]
    u = prim(cands[0])
    v = None
    for c in cands[1:]:
        if cross(u, c) != (0, 0, 0):
            v = prim(c)
            break
    assert v is not None and dot(u, a) == 0 and dot(v, a) == 0
    return u, v

def popcount(x):
    return bin(x).count('1')

# ---------------- projective masks (exact) ----------------
def projective_masks(cfg, conservative=False):
    """Return dict mask -> description.  Exact enumeration of the excluded word
    sets of orthonormal Bob bases (types a-d, see notes).  conservative=True
    adds every 3-ray triple for type (d) without the realizability test."""
    out = {}
    def add(mk, desc):
        if mk and mk not in out:
            out[mk] = desc
    L = cfg.lines
    n = len(L)
    for i in range(n):
        for j in range(i+1, n):
            if dot(L[i], L[j]) == 0:
                b3 = prim(cross(L[i], L[j]))
                add(cfg.Hl[i] & cfg.Hl[j] & cfg.Hv(b3), ('a', L[i], L[j], b3))
    for i in range(n):
        for (x, k, a) in cfg.rays:
            b2 = cross(L[i], a)
            if b2 == (0, 0, 0):
                continue
            b2 = prim(b2)
            b3 = prim(cross(L[i], b2))
            add(cfg.Hl[i] & cfg.Hv(b2) & cfg.Hv(b3), ('b', L[i], b2, b3))
    for (x, k, a) in cfg.rays:
        add(cfg.Hv(a) & cfg.C[x][k], ('c', a))
    for (r1, r2, r3) in itertools.combinations(cfg.rays, 3):
        if len({r1[0], r2[0], r3[0]}) < 3:
            continue
        mk = cfg.C[r1[0]][r1[1]] & cfg.C[r2[0]][r2[1]] & cfg.C[r3[0]][r3[1]]
        if not mk or mk in out:
            continue
        ok = conservative or any(free_triple_ok(p[0][2], p[1][2], p[2][2])
                                 for p in itertools.permutations((r1, r2, r3)))
        if ok:
            add(mk, ('d', r1[2], r2[2], r3[2]))
    return out

def free_triple_ok(a1, a2, a3):
    """Exists orthonormal (b1,b2,b3) with b_j perp a_j (real; complex adds
    nothing).  Condition: exists b1 in a1^perp, b1 != 0, with
    <a2,a3>|b1|^2 = <a2,b1><b1,a3>  <=>  det(M) <= 0."""
    u, v = plane_basis(a1)
    G = [[dot(u, u), dot(u, v)], [dot(v, u), dot(v, v)]]
    p2 = (dot(a2, u), dot(a2, v))
    p3 = (dot(a3, u), dot(a3, v))
    g = dot(a2, a3)
    M = [[Fr(g*G[r][c]) - Fr(p2[r]*p3[c] + p2[c]*p3[r], 2) for c in range(2)] for r in range(2)]
    det = M[0][0]*M[1][1] - M[0][1]*M[1][0]
    return det <= 0

def maximal_masks(masks):
    ms = sorted(set(masks), key=lambda x: -popcount(x))
    keep = []
    for mk in ms:
        if not any((mk | k) == k for k in keep):
            keep.append(mk)
    return keep
