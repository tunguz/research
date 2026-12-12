#!/usr/bin/env python3
"""F1-1 stress verification: independent rebuild of the seven-basis Fourier
configuration (no import of the track's code).  Rays, words, special lines,
planes and hit masks are rebuilt from the formula; the track's generator
indices are translated through the vectors stored in
uniform_bound_certificate_data.json and matched against this rebuild."""
import itertools, json, os
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
zeta = np.exp(1j * np.pi / 3)
omega = zeta ** 2


def same(a, b, tol=1e-9):
    return abs(abs(np.vdot(a, b)) - np.linalg.norm(a) * np.linalg.norm(b)) < tol


def build():
    F = np.array([[omega ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    bases = [np.eye(3, dtype=complex)]
    for b in range(6):
        bases.append(np.diag([1, 1, zeta ** b]) @ F)
    rays = []
    for B in bases:
        assert np.allclose(B.conj().T @ B, np.eye(3))
        for k in range(3):
            rays.append(B[:, k] / np.linalg.norm(B[:, k]))
    words = list(itertools.product(range(3), repeat=7))
    return rays, words


def perp_basis(a):
    """3x2 orthonormal basis of {v : a^dag v = 0}."""
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    U = vh[1:].conj().T
    assert np.allclose(a.conj() @ U, 0, atol=1e-13) and np.allclose(U.conj().T @ U, np.eye(2))
    return U


class Conf:
    def __init__(self):
        self.rays, self.words = build()
        R = self.rays
        lines = []
        for a, b in itertools.combinations(R, 2):
            if same(a, b):
                continue
            c = np.conj(np.cross(a, b)); c = c / np.linalg.norm(c)
            if not any(same(c, d) for d in lines):
                lines.append(c)
        self.lines = lines
        self.nl = len(lines)
        self.U = [perp_basis(a) for a in R]
        self.ng = self.nl + 21
        NW = len(self.words)
        riw = np.zeros((21, NW), dtype=bool)
        for i, w in enumerate(self.words):
            for x, o in enumerate(w):
                riw[3 * x + o, i] = True
        self.riw = riw
        self.line_inc = [[s for s, a in enumerate(R) if abs(np.vdot(a, v)) < 1e-9] for v in lines]
        hit = np.zeros((self.ng, NW), dtype=bool)
        for g, inc in enumerate(self.line_inc):
            hit[g] = riw[inc].any(axis=0)
        for p in range(21):
            hit[self.nl + p] = riw[p]
        self.hit = hit
        self.widx = {w: i for i, w in enumerate(self.words)}

    def map_track_generators(self):
        """track index -> my index, via the stored vectors; checks incidences and hit counts."""
        d = json.load(open(os.path.join(LAND, 'uniform_bound_certificate_data.json')))
        mp = []
        for g in d['generators']:
            if g['type'] == 'line':
                v = np.array([complex(*z) for z in g['vector']])
                c = [h for h in range(self.nl) if same(self.lines[h], v)]
                assert len(c) == 1
                inc = sorted(3 * s + o for s, o in g['incident_rays_(setting,outcome)'])
                assert inc == sorted(self.line_inc[c[0]]), (inc, self.line_inc[c[0]])
            else:
                a = np.array([complex(*z) for z in g['ray']])
                c = [self.nl + p for p in range(21) if same(self.rays[p], a)]
                assert len(c) == 1
                s, o = g['ray_(setting,outcome)']
                assert c[0] - self.nl == 3 * s + o
            assert int(self.hit[c[0]].sum()) == g['hit_words'], (g['index'], self.hit[c[0]].sum(), g['hit_words'])
            mp.append(c[0])
        assert sorted(mp) == list(range(self.ng))
        return mp, d
