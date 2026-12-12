"""Independent exact construction of the E57 six-basis configuration
[10,11,12,14,16,19] (written from scratch for the E1-xcheck verification).

Exact arithmetic: Eisenstein integers a + b*z with z = exp(i pi/3) (z^2 = z - 1),
stored as integer pairs (a, b).  Rays are vectors in Z[z]^3; special lines are
conj(a x b) for pairs of distinct Alice rays, deduplicated projectively by
exact cross products.  Words are indexed lexicographically (itertools.product),
word index = sum_x w[x] * 3^(5-x).
"""
import itertools
import numpy as np

Z6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]   # z^k as a + b z


def e_mul(p, q):
    a, b = p
    c, d = q
    return (a * c - b * d, a * d + b * c + b * d)


def e_add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def e_sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def e_conj(p):
    a, b = p
    return (a + b, -b)


def e_to_c(p):
    return p[0] + p[1] * (0.5 + 0.5j * np.sqrt(3.0))


def v_inner(u, v):
    """<u, v> = sum conj(u_i) v_i, exact."""
    s = (0, 0)
    for x, y in zip(u, v):
        s = e_add(s, e_mul(e_conj(x), y))
    return s


def v_cross(u, v):
    return [e_sub(e_mul(u[1], v[2]), e_mul(u[2], v[1])),
            e_sub(e_mul(u[2], v[0]), e_mul(u[0], v[2])),
            e_sub(e_mul(u[0], v[1]), e_mul(u[1], v[0]))]


def v_conj(u):
    return [e_conj(x) for x in u]


def is_zero_vec(u):
    return all(x == (0, 0) for x in u)


def same_line(u, v):
    return is_zero_vec(v_cross(u, v))


def library_e57():
    """Ray list in the same enumeration order as product([0, z^0..z^5], repeat=3)
    with first-occurrence deduplication; entries None (zero) or exponent k."""
    vals = [None] + list(range(6))
    rays = []
    for t in itertools.product(vals, repeat=3):
        if all(x is None for x in t):
            continue
        dup = False
        for r in rays:
            if [x is None for x in r] != [x is None for x in t]:
                continue
            diffs = {(a - b) % 6 for a, b in zip(t, r) if a is not None}
            if len(diffs) == 1:
                dup = True
                break
        if not dup:
            rays.append(t)
    return rays


def exp_to_vec(t):
    return [(0, 0) if x is None else Z6[x % 6] for x in t]


def bases_of(rays):
    vecs = [exp_to_vec(r) for r in rays]
    n = len(vecs)
    orth = [[v_inner(vecs[i], vecs[j]) == (0, 0) for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    out.append((i, j, k))
    return out


IDX = [10, 11, 12, 14, 16, 19]


class Geo:
    def __init__(self, idx=IDX):
        lib = library_e57()
        B = bases_of(lib)
        self.lib_rays, self.lib_bases = lib, B
        self.exps = [[lib[i] for i in B[b]] for b in idx]        # 6 x 3 exponent triples
        self.m = len(idx)
        self.rays = [exp_to_vec(t) for Bs in self.exps for t in Bs]   # slot s = 3x + o
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        self.widx = {w: i for i, w in enumerate(self.words)}
        self.fix = [[sum(1 << i for i, w in enumerate(self.words) if w[x] == o) for o in range(3)]
                    for x in range(self.m)]
        # special lines
        lines = []
        for s1, s2 in itertools.combinations(range(len(self.rays)), 2):
            v = v_conj(v_cross(self.rays[s1], self.rays[s2]))
            assert not is_zero_vec(v)
            if not any(same_line(v, u) for u in lines):
                lines.append(v)
        self.lines = lines
        self.inc = [frozenset(s for s, a in enumerate(self.rays) if v_inner(a, v) == (0, 0)) for v in lines]
        self.line_masks = []
        for I in self.inc:
            h = 0
            for s in I:
                x, o = self.slot[s]
                h |= self.fix[x][o]
            self.line_masks.append(h)
        # planes a^perp for every Alice ray, basis = the two other rays of a's basis
        self.plane_masks = [self.fix[x][o] for (x, o) in self.slot]
        self.plane_basis = []
        for (x, o) in self.slot:
            others = [self.rays[3 * x + p] for p in range(3) if p != o]
            self.plane_basis.append(others)
        self.masks = self.line_masks + self.plane_masks
        self.nl = len(self.lines)
        self.ng = len(self.masks)
        # float data
        self.flines = [self._fvec(v) for v in self.lines]
        self.fplanes = [np.array([self._fvec(u) for u in P]).T for P in self.plane_basis]   # 3x2
        self.elig_by_word = [0] * self.nw
        for g, mk in enumerate(self.masks):
            mm = mk
            while mm:
                low = mm & -mm
                w = low.bit_length() - 1
                mm ^= low
                self.elig_by_word[w] |= 1 << g

    @staticmethod
    def _fvec(v):
        c = np.array([e_to_c(x) for x in v], dtype=complex)
        return c / np.linalg.norm(c)

    def elig(self, T):
        """bitmask of generators whose mask contains every word of word-bitmask T."""
        E = (1 << self.ng) - 1
        mm = T
        while mm:
            low = mm & -mm
            w = low.bit_length() - 1
            mm ^= low
            E &= self.elig_by_word[w]
        return E
