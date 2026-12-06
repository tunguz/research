"""Minimum number of projective Bob settings for a given Alice configuration.

Maximally entangled qutrit pair (or, equivalently, any state after moving the
marginal into Alice's steered rays).  Alice: m orthonormal bases given by
their STEERED rays.  Bob: any orthonormal bases, continuously oriented.

Candidate Bob bases (exhaustive up to domination, following the case split of
the pc1816 projective proof, generalised to arbitrary Alice rays):
  (i)   three mutually orthogonal special lines,
  (ii)  two orthogonal special lines and their common perpendicular,
  (iii) a special line r, an Alice ray a: {r, perp(r,a), perp(r, perp(r,a))},
  (iv)  r an Alice ray, the other two outcomes free in r^perp: mask bounded by
        {w : r in w and w meets N(r)},
  (v)   no special line: each outcome has <= 1 incidence, distinct Alice rays
        in three distinct settings: the 3-subcube masks (upper bounds).
A special line is a ray orthogonal to >= 2 distinct Alice rays.
"""
import itertools
import numpy as np

TOL = 1e-9


def normalize(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


def perp(a, b):
    c = np.conj(np.cross(a, b))
    n = np.linalg.norm(c)
    return None if n < 1e-12 else c / n


def is_orth(a, b, tol=TOL):
    return abs(np.vdot(a, b)) < tol


def same_ray(a, b, tol=TOL):
    return abs(abs(np.vdot(a, b)) - 1) < tol


def dedupe(rays, tol=TOL):
    out = []
    for r in rays:
        if r is None:
            continue
        if not any(same_ray(r, s, tol) for s in out):
            out.append(r)
    return out


def free_basis(a1, a2, a3, grid=(60, 120)):
    """Orthonormal (v1,v2,v3) with v_i orthogonal to a_i, or None (numerical)."""
    from scipy.optimize import least_squares
    _, _, vh = np.linalg.svd(a1.conj()[None, :])
    p, q = vh[1].conj(), vh[2].conj()
    def build(th, ph):
        v1 = np.cos(th) * p + np.exp(1j * ph) * np.sin(th) * q
        v2 = perp(v1, a2)
        if v2 is None:                      # v1 parallel to a2: v2,v3 free in a2-perp
            v3 = perp(a2, a3)
            if v3 is None:
                return None
            return (v1, perp(v1, v3), v3)
        v3 = perp(v1, v2)
        return (v1, v2, v3)
    def f(t):
        b = build(*t)
        if b is None:
            return [1.0, 1.0]
        z = np.vdot(a3, b[2])
        return [z.real, z.imag]
    ths = np.linspace(0, np.pi / 2, grid[0]); phs = np.linspace(0, 2 * np.pi, grid[1], endpoint=False)
    vals = []
    for th in ths:
        for ph in phs:
            r = f((th, ph)); vals.append((r[0] ** 2 + r[1] ** 2, th, ph))
    vals.sort()
    for _, th, ph in vals[:6]:
        sol = least_squares(f, [th, ph], xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.linalg.norm(sol.fun) < 1e-11:
            b = build(*sol.x)
            if b is not None and all(is_orth(u, w, 1e-9) for u, w in itertools.combinations(b, 2)):
                return b
    # degenerate branches: v1 = a2 when a2 is orthogonal to a1
    if is_orth(a1, a2):
        v3 = perp(a2, a3)
        if v3 is not None:
            return (a2, perp(a2, v3), v3)
    return None


class Config:
    def __init__(self, alice, tol=TOL, frames=False):
        """alice: list of settings, each a list of steered rays.  With
        frames=False every setting must be an orthonormal basis; with
        frames=True a setting may be any rank-one POVM (tight frame) of any
        size -- the Bob-side case split does not use Alice orthogonality."""
        self.tol = tol
        self.alice = [[normalize(v) for v in B] for B in alice]
        self.m = len(self.alice)
        if not frames:
            for B in self.alice:
                assert len(B) == 3
                for a, b in itertools.combinations(B, 2):
                    assert is_orth(a, b, 1e-7), 'Alice basis not orthonormal'
        self.rays = [v for B in self.alice for v in B]           # slot list
        self.slot = [(x, o) for x in range(self.m) for o in range(len(self.alice[x]))]
        self.words = list(itertools.product(*[range(len(B)) for B in self.alice]))
        self.ALL = (1 << len(self.words)) - 1
        self.fix = [[sum(1 << i for i, w in enumerate(self.words) if w[x] == o)
                     for o in range(len(self.alice[x]))] for x in range(self.m)]

    def hit_mask(self, v, ray=None):
        """Words containing an Alice ray orthogonal to v (or equal to `ray`)."""
        h = 0
        for s, a in enumerate(self.rays):
            if (is_orth(a, v, self.tol) if ray is None else same_ray(a, ray, self.tol)):
                x, o = self.slot[s]
                h |= self.fix[x][o]
        return h

    def incidence(self, v):
        return frozenset(s for s, a in enumerate(self.rays) if is_orth(a, v, self.tol))

    def special_lines(self):
        cands = []
        for a, b in itertools.combinations(self.rays, 2):
            if not same_ray(a, b, self.tol):
                cands.append(perp(a, b))
        return dedupe(cands, self.tol)

    def candidate_masks(self, include_free=True):
        S = self.special_lines()
        self.S = S
        inc = [self.incidence(s) for s in S]
        hit = [self.hit_mask(s) for s in S]
        n = len(S)
        orthm = np.array([[is_orth(S[i], S[j], self.tol) for j in range(n)] for i in range(n)])
        masks = {}

        def add(mask, kind, vecs):
            if mask and (mask not in masks):
                masks[mask] = (kind, vecs)

        # (i) and (ii)
        for i in range(n):
            for j in range(i + 1, n):
                if not orthm[i, j]:
                    continue
                t = perp(S[i], S[j])
                add(hit[i] & hit[j] & self.hit_mask(t), 'ii', (S[i], S[j], t))
        # (iii)
        for i in range(n):
            r = S[i]
            for a in self.rays:
                if same_ray(a, r, self.tol):
                    continue
                v2 = perp(r, a)
                if v2 is None:
                    continue
                v3 = perp(r, v2)
                add(hit[i] & self.hit_mask(v2) & self.hit_mask(v3), 'iii', (r, v2, v3))
        # (iv) r an Alice ray, two free outcomes in r^perp
        for s, r in enumerate(self.rays):
            contains_r = 0
            for s2, a in enumerate(self.rays):
                if same_ray(a, r, self.tol):
                    x, o = self.slot[s2]
                    contains_r |= self.fix[x][o]
            add(contains_r & self.hit_mask(r), 'iv', (r,))
        # (v) no special line: three distinct Alice rays a1,a2,a3, one per outcome.
        #     mask = words meeting each a_i (a shared ray counts in every basis
        #     that contains it).  'conservative' keeps all triples (valid upper
        #     bound for lower-bound proofs); 'realizable' keeps only triples for
        #     which an orthonormal v_i _|_ a_i exists (numerical check).
        if include_free:
            distinct = []
            for s_, a in enumerate(self.rays):
                if not any(same_ray(a, b, self.tol) for b in distinct):
                    distinct.append(a)
            hits = [self.hit_mask(None, ray=a) for a in distinct]
            for i, j, k in itertools.combinations(range(len(distinct)), 3):
                mk = hits[i] & hits[j] & hits[k]
                if not mk or mk in masks:
                    continue
                if include_free == 'realizable':
                    sol = free_basis(distinct[i], distinct[j], distinct[k])
                    if sol is None:
                        continue
                    add(mk, 'v', tuple(sol))
                else:
                    add(mk, 'v', (distinct[i], distinct[j], distinct[k]))
        return masks

    def summary(self):
        S = self.special_lines()
        hist = {}
        for s in S:
            k = len(self.incidence(s))
            hist[k] = hist.get(k, 0) + 1
        return {'special_lines': len(S), 'incidence_hist': hist}


def any_state_masks(C):
    """Upper-bound exclusion masks valid for EVERY shared state and EVERY Bob
    POVM, for fixed Alice rays.  A rank-one refinement of an excluding Bob
    setting has every vector incident to some Alice ray and spans C^3, so its
    mask lies inside hit(v1)&hit(v2)&hit(v3) for three independent vectors.
    Each v is a special line (fixed) or a vector with a single incidence a
    (free in a^perp, hit = contains(a)).  Families:
      (a) three independent special lines
      (b) two independent special lines s,t and a ray a, a not parallel to perp(s,t)
      (c) one special line s and a ray a with s not orthogonal to a
      (d) two distinct rays a, b
    Three single-incidence planes or one line plus two planes are dominated by
    (c)/(d)."""
    S = C.special_lines()
    hit = [C.hit_mask(s) for s in S]
    n = len(S)
    distinct = []
    for a in C.rays:
        if not any(same_ray(a, c, C.tol) for c in distinct):
            distinct.append(a)
    cont = [C.hit_mask(None, ray=a) for a in distinct]
    out = set()
    Smat = np.array(S)
    # (a)
    for i in range(n):
        for j in range(i + 1, n):
            mij = hit[i] & hit[j]
            if not mij:
                continue
            pij = perp(S[i], S[j])
            for k in range(j + 1, n):
                if abs(np.vdot(pij, S[k])) > 1e-7:      # independent
                    m = mij & hit[k]
                    if m:
                        out.add(m)
            # (b)
            for r, a in enumerate(distinct):
                if not same_ray(a, pij, C.tol):
                    m = mij & cont[r]
                    if m:
                        out.add(m)
    # (c)
    for i in range(n):
        for r, a in enumerate(distinct):
            if not is_orth(S[i], a, C.tol):
                m = hit[i] & cont[r]
                if m:
                    out.add(m)
    # (d)
    for r1 in range(len(distinct)):
        for r2 in range(r1 + 1, len(distinct)):
            m = cont[r1] & cont[r2]
            if m:
                out.add(m)
    return list(out)
