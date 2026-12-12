"""Exact and floating-point geometry of the seven-basis Fourier configuration
'mubF6_s6:000|001|002|003|004|005' (standard basis + diag(1,1,zeta^b) F, b=0..5).

Steered rays are taken from attack/povm/families/data/cfg_queue1.json (same
convention and ordering as round one: distinct_bases(to_alice(cfg['alice']))).
Each Fourier ray is (1, z2, z3)/sqrt3 with sixth roots z2, z3; we store the
unnormalised integer vector (1, z2, z3) in Z[w], w = exp(2 pi i/3).

Elements of Q(w) are pairs (a, b) = a + b w.
Generators (as in search/povm_check.Cone):
  * special lines: perp(a, b) = conj(a x b) for all pairs of distinct Alice
    rays (any settings), deduplicated (a line orthogonal to >= 2 Alice rays);
  * planes a^perp for each Alice ray a.
mask(line v) = words containing a ray orthogonal to v; mask(plane a) = words
containing a.
"""
import itertools
import json
import os
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
CFG = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
NAME = 'mubF6_s6:000|001|002|003|004|005'

W = np.exp(2j * np.pi / 3)

# ---------------------------------------------------------------- Q(w) arithmetic
ZERO = (0, 0)
ONE = (1, 0)
SIXTH = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # zeta^k, zeta = 1 + w


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zneg(x):
    return (-x[0], -x[1])


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def zconj(x):
    a, b = x
    return (a - b, -b)


def znorm(x):
    a, b = x
    return a * a - a * b + b * b


def zdiv(x, y):
    n = znorm(y)
    p = zmul(x, zconj(y))
    return (Fraction(p[0]) / n, Fraction(p[1]) / n)


def zfloat(x):
    return float(x[0]) + float(x[1]) * W


def zreal(x):
    """real part of a + b w  (= a - b/2)"""
    return Fraction(x[0]) - Fraction(x[1]) / 2


def vfloat(v):
    return np.array([zfloat(x) for x in v], dtype=complex)


def vinner(u, v):
    """<u, v> = sum conj(u_i) v_i"""
    s = ZERO
    for a, b in zip(u, v):
        s = zadd(s, zmul(zconj(a), b))
    return s


def vcross(a, b):
    return (zsub(zmul(a[1], b[2]), zmul(a[2], b[1])),
            zsub(zmul(a[2], b[0]), zmul(a[0], b[2])),
            zsub(zmul(a[0], b[1]), zmul(a[1], b[0])))


def vperp(a, b):
    c = vcross(a, b)
    return tuple(zconj(x) for x in c)


def iszero(v):
    return all(x == ZERO or (x[0] == 0 and x[1] == 0) for x in v)


def parallel(u, v):
    return iszero(vcross(u, v))


def canon(v):
    """canonical representative of the line through v (first nonzero entry 1)"""
    k = next(i for i, x in enumerate(v) if x != ZERO and not (x[0] == 0 and x[1] == 0))
    return tuple(zdiv(x, v[k]) for x in v)


# ---------------------------------------------------------------- configuration
def match_root(z):
    if abs(z) < 1e-9:
        return ZERO
    best = min(range(6), key=lambda k: abs(z - zfloat(SIXTH[k])))
    assert abs(z - zfloat(SIXTH[best])) < 1e-9
    return SIXTH[best]


def load_alice():
    cfgs = {c['name']: c for c in json.load(open(CFG))}
    spec = cfgs[NAME]['alice']
    al = [[np.array([complex(*z) for z in v]) for v in B] for B in spec]
    out = []
    for B in al:
        Bx = []
        for v in B:
            v = np.asarray(v, dtype=complex)
            k = int(np.argmax(np.abs(v) > 1e-9))
            v = v / v[k]              # first nonzero entry = 1
            Bx.append(tuple(match_root(z) for z in v))
        out.append(Bx)
    return al, out


class Geometry:
    def __init__(self):
        self.alice_float, self.alice = load_alice()
        self.m = len(self.alice)
        assert self.m == 7
        self.rays = [v for B in self.alice for v in B]                  # 21 exact rays
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        self.nr = len(self.rays)
        for B in self.alice:
            for a, b in itertools.combinations(B, 2):
                assert vinner(a, b) == ZERO
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        self.widx = {w: i for i, w in enumerate(self.words)}
        # word masks by (setting, outcome)
        self.fix = [[sum(1 << i for i, w in enumerate(self.words) if w[x] == o) for o in range(3)]
                    for x in range(self.m)]
        # special lines
        lines = {}
        for i, j in itertools.combinations(range(self.nr), 2):
            p = vperp(self.rays[i], self.rays[j])
            assert not iszero(p)
            key = canon(p)
            if key not in lines:
                lines[key] = p
        self.lines = list(lines.values())
        self.nl = len(self.lines)
        self.line_inc = [frozenset(s for s, a in enumerate(self.rays) if vinner(a, v) == ZERO)
                         for v in self.lines]
        assert all(len(I) >= 2 for I in self.line_inc)
        self.line_mask = []
        for I in self.line_inc:
            mk = 0
            for s in I:
                x, o = self.slot[s]
                mk |= self.fix[x][o]
            self.line_mask.append(mk)
        self.plane_mask = [self.fix[x][o] for (x, o) in self.slot]
        self.gen_mask = self.line_mask + self.plane_mask
        self.ng = len(self.gen_mask)
        # exact plane bases (two independent vectors orthogonal to a)
        self.plane_basis = []
        E = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]
        for a in self.rays:
            cands = [vperp(a, e) for e in E]
            cands = [c for c in cands if not iszero(c)]
            u1 = cands[0]
            u2 = vperp(a, u1)
            assert vinner(a, u1) == ZERO and vinner(a, u2) == ZERO and not iszero(u2)
            self.plane_basis.append((u1, u2))
        # float versions
        self.rays_f = [vfloat(v) / np.linalg.norm(vfloat(v)) for v in self.rays]
        self.lines_f = [vfloat(v) / np.linalg.norm(vfloat(v)) for v in self.lines]
        self.planes_f = []
        for (u1, u2) in self.plane_basis:
            U = np.array([vfloat(u1), vfloat(u2)]).T
            q, _ = np.linalg.qr(U)
            self.planes_f.append(q)            # 3x2 orthonormal basis of a^perp
        # eligibility of each word: bitmask over generators
        self.elig = []
        for i in range(self.nw):
            e = 0
            for g, mk in enumerate(self.gen_mask):
                if (mk >> i) & 1:
                    e |= 1 << g
            self.elig.append(e)
        self.ALLW = (1 << self.nw) - 1
        self.ALLG = (1 << self.ng) - 1

    # ------------------------------------------------------------ helpers
    def closure(self, E):
        """all words w with E subset of elig(w)"""
        c = self.ALLW
        g = 0
        x = E
        while x:
            low = x & -x
            g = low.bit_length() - 1
            c &= self.gen_mask[g]
            x ^= low
        return c

    def elig_of(self, wordset):
        E = self.ALLG
        for w in wordset:
            E &= self.elig[w]
        return E

    def gens_of(self, E):
        L = [g for g in range(self.nl) if (E >> g) & 1]
        P = [g - self.nl for g in range(self.nl, self.ng) if (E >> g) & 1]
        return L, P

    # ------------------------------------------------------------ symmetries
    def symmetries(self):
        """Monomial (anti)unitaries P diag(1, z2, z3) (z sixth roots), optionally
        composed with complex conjugation, mapping the set of Alice bases onto
        itself.  Returns list of dicts with U (3x3 complex), conj flag, ray
        permutation, word permutation, generator permutation."""
        out = []
        seen = set()
        rkey = {canon(v): s for s, v in enumerate(self.rays)}
        lkey = {canon(v): g for g, v in enumerate(self.lines)}
        for P in itertools.permutations(range(3)):
            for a in range(6):
                for b in range(6):
                    d = [ONE, SIXTH[a], SIXTH[b]]
                    for cj in (False, True):
                        def act(v):
                            vv = [zconj(x) for x in v] if cj else list(v)
                            vv = [zmul(d[i], vv[i]) for i in range(3)]
                            res = [None] * 3
                            for i in range(3):
                                res[P[i]] = vv[i]
                            return tuple(res)
                        img = []
                        ok = True
                        for v in self.rays:
                            t = rkey.get(canon(act(v)))
                            if t is None:
                                ok = False
                                break
                            img.append(t)
                        if not ok:
                            continue
                        xmap = {}
                        for s, t in enumerate(img):
                            x, _ = self.slot[s]
                            x2, _ = self.slot[t]
                            if xmap.setdefault(x, x2) != x2:
                                ok = False
                        if not ok or len(set(xmap.values())) != self.m:
                            continue
                        wp = []
                        for w in self.words:
                            w2 = [None] * self.m
                            for x, o in enumerate(w):
                                x2, o2 = self.slot[img[3 * x + o]]
                                w2[x2] = o2
                            wp.append(self.widx[tuple(w2)])
                        key = tuple(wp)
                        if key in seen:
                            continue
                        seen.add(key)
                        gp = []
                        for v in self.lines:
                            gp.append(lkey[canon(act(v))])
                        gp += [self.nl + t for t in img]
                        Pm = np.zeros((3, 3))
                        for i in range(3):
                            Pm[P[i], i] = 1
                        U = Pm @ np.diag([zfloat(x) for x in d])
                        out.append({'P': P, 'd': (a, b), 'conj': cj, 'U': U, 'ray_perm': img,
                                    'word_perm': wp, 'gen_perm': gp})
        return out


def act_G(sym, G):
    U = sym['U']
    Gc = np.conj(G) if sym['conj'] else G
    return U @ Gc @ U.conj().T


def perm_mask(mask, perm):
    out = 0
    x = mask
    while x:
        low = x & -x
        out |= 1 << perm[low.bit_length() - 1]
        x ^= low
    return out


def popcount(x):
    return bin(x).count('1')


if __name__ == '__main__':
    import time
    t = time.time()
    g = Geometry()
    print('rays', g.nr, 'lines', g.nl, 'gens', g.ng, 'words', g.nw, '%.1fs' % (time.time() - t))
    from collections import Counter
    print('line incidence histogram', Counter(len(I) for I in g.line_inc))
    print('line mask sizes', Counter(popcount(m) for m in g.line_mask))
    syms = g.symmetries()
    print('symmetries', len(syms), '%.1fs' % (time.time() - t))
    for B in g.alice:
        print(B)
