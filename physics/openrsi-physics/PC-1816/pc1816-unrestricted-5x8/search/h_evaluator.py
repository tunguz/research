"""Projective Bob measurements for a NON-maximally entangled pure state.

Convention: Alice's steered rays a are orthonormal triples (her projective
measurements), Bob's rank-one outcome vectors v satisfy  sum_b v_b v_b^* = G
for every setting (G = transpose of Alice's reduced state, positive definite).
A three-outcome Bob setting is then a triple that is orthogonal in the metric
H = G^{-1}:  v_i^* H v_j = 0.  Zero probability iff <a, v> = 0 (Euclidean).

Exhaustive case split for an H-orthogonal triple whose three vectors all have
an Alice incidence (otherwise it excludes nothing):
  (ii)  two special lines s,t with s^*Ht = 0; third = perp(Hs, Ht)
  (iii) one special line r and an Alice ray a with a not parallel to Hr:
        v2 = perp(a, Hr), v3 = perp(Hr, Hv2)
  (ivH) v1 = H^{-1} b for an Alice ray b, v2,v3 free in b^perp (killed by b):
        mask = hit(H^{-1} b) & contains(b)
  (v)   three non-special vectors with distinct incidences (upper bound masks,
        all triples kept: valid for lower bounds)
For H = I this reduces to evaluator.Config.
"""
import itertools
import numpy as np
from evaluator import Config, perp, same_ray, is_orth, dedupe, normalize


class HConfig(Config):
    def __init__(self, alice, H, tol=1e-9):
        super().__init__(alice, tol)
        H = np.asarray(H, dtype=complex)
        H = (H + H.conj().T) / 2
        assert np.all(np.linalg.eigvalsh(H) > 0)
        self.H = H / np.trace(H).real * 3
        self.Hinv = np.linalg.inv(self.H)

    def horth(self, u, v):
        return abs(np.vdot(u, self.H @ v)) < self.tol * 10

    def candidate_masks(self, include_free=True):
        H = self.H
        S = self.special_lines()
        self.S = S
        hit = [self.hit_mask(s) for s in S]
        n = len(S)
        HS = np.array([H @ s for s in S])
        G = np.abs(np.array(S).conj() @ HS.T) < self.tol * 10
        masks = {}

        def add(mask, kind, vecs):
            if mask and mask not in masks:
                masks[mask] = (kind, vecs)

        for i in range(n):
            for j in range(i + 1, n):
                if G[i, j]:
                    t = perp(HS[i], HS[j])
                    if t is not None:
                        add(hit[i] & hit[j] & self.hit_mask(t), 'ii', (S[i], S[j], t))
        for i in range(n):
            Hr = HS[i]
            for a in self.rays:
                v2 = perp(a, Hr)
                if v2 is None:
                    continue
                v3 = perp(Hr, H @ v2)
                if v3 is None:
                    continue
                add(hit[i] & self.hit_mask(v2) & self.hit_mask(v3), 'iii', (S[i], v2, v3))
        for b in self.rays:
            v1 = normalize(self.Hinv @ b)
            cb = 0
            for s2, a in enumerate(self.rays):
                if same_ray(a, b, self.tol):
                    x, o = self.slot[s2]
                    cb |= self.fix[x][o]
            add(self.hit_mask(v1) & cb, 'ivH', (v1, b))
        if include_free:
            distinct = []
            for a in self.rays:
                if not any(same_ray(a, c, self.tol) for c in distinct):
                    distinct.append(a)
            hits = [self.hit_mask(None, ray=a) for a in distinct]
            for i, j, k in itertools.combinations(range(len(distinct)), 3):
                add(hits[i] & hits[j] & hits[k], 'v', (distinct[i], distinct[j], distinct[k]))
        return masks


def strong_triples(C, threshold):
    """Linearly independent triples of special lines with exclusion >= threshold."""
    from cover import popcount
    S = C.special_lines()
    hit = [C.hit_mask(s) for s in S]
    out = []
    n = len(S)
    for i, j, k in itertools.combinations(range(n), 3):
        m = hit[i] & hit[j]
        if bin(m).count('1') < threshold:
            continue
        m &= hit[k]
        if bin(m).count('1') < threshold:
            continue
        M = np.array([S[i], S[j], S[k]]).T
        if abs(np.linalg.det(M)) < 1e-8:
            continue
        out.append(((i, j, k), m))
    return S, out


def h_cone_generators(S, t):
    """Rank-one generators u u^* of {H > 0 : t is H-orthogonal}."""
    i, j, k = t
    us = [perp(S[j], S[k]), perp(S[i], S[k]), perp(S[i], S[j])]
    return [np.outer(u, u.conj()) for u in us]


def hvec(X):
    return np.concatenate([X.real.ravel(), X.imag.ravel()])


def common_H(S, t1, t2, tol=1e-9):
    """A positive definite H making both triples H-orthogonal, or None."""
    A = np.array([hvec(X) for X in h_cone_generators(S, t1)] +
                 [-hvec(X) for X in h_cone_generators(S, t2)]).T     # 18 x 6
    _, sv, vh = np.linalg.svd(A)
    null = vh[np.sum(sv > tol):]
    if len(null) != 1:
        return None if len(null) == 0 else 'family'
    d = null[0]
    if np.all(d > tol) or np.all(d < -tol):
        d = np.abs(d)
        Hm = sum(d[q] * X for q, X in enumerate(h_cone_generators(S, t1)))
        return Hm / np.trace(Hm).real * 3
    return None
