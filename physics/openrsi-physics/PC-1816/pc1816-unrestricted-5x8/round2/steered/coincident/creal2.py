#!/usr/bin/env python3
"""Numerical realizability of a coincident-ray candidate (E, C) with merged vertices (track M2).
Numerical only (Levenberg-Marquardt, analytic Jacobian from nonmax/real3.py, imported read-only).

Phi picture: one vector slot per coincidence class (a coincidence u ~ v means Alice's measurement
vectors phi_u, phi_v span the same ray, so they can share a slot up to a phase); every setting's
three slots must be orthonormal (unitary U_x); every edge (u, v) means phi_u^* G phi_v = 0 with
G = diag(1, e^{s1}, e^{s2}), s = SMAX tanh(t).  SMAX = 7 covers the admissible region of 5x8
and 4x11 (g ratio up to 4 m^2 <= 900 < e^7).
"""
import os
import sys

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax'))
if NONMAX not in sys.path:
    sys.path.insert(0, NONMAX)
import real3  # noqa: E402

real3.SMAX = 7.0
TOL = 1e-20


def classes(P, C):
    parent = {(x, i): (x, i) for x in range(P) for i in range(3)}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for a, b in C:
        ra, rb = find(tuple(a)), find(tuple(b))
        if ra != rb:
            parent[ra] = rb
    reps = sorted({find(v) for v in parent})
    slot = {v: reps.index(find(v)) for v in parent}
    return slot, len(reps)


class MProblem(real3.Problem):
    def __init__(self, P, E, C):
        self.P = P
        self.nl = 0
        slot, nvec = classes(P, C)
        self.slot = slot
        self.nvec = nvec
        self.n = 6 * nvec + 2
        pairs = set()
        self.bad = False
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    a, b = slot[(x, i)], slot[(x, j)]
                    if i != j and a == b:
                        self.bad = True          # two vertices of one setting merged: impossible
                    pairs.add(('I', min(a, b), max(a, b), 1.0 if i == j else 0.0))
        for u, v in E:
            a, b = slot[tuple(u)], slot[tuple(v)]
            if a == b:
                self.bad = True                  # an edge inside a class: u^* u = 0 impossible
            pairs.add(('G', min(a, b), max(a, b), 0.0))
        self.pairs = sorted(pairs)
        self.m = sum(1 if (a == b) else 2 for _, a, b, _ in self.pairs)
        self.mpad = max(self.m, self.n)

    def start(self, rng):
        V = rng.normal(size=(self.nvec, 3)) + 1j * rng.normal(size=(self.nvec, 3))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        return np.concatenate([V.real.ravel(), V.imag.ravel(), rng.normal(scale=0.7, size=2)])


def test(P, E, C, starts=32, seed0=0, max_nfev=1000):
    pb = MProblem(P, E, C)
    if pb.bad:
        return False, np.inf, None, pb
    best = (np.inf, None)
    for k in range(starts):
        try:
            c, z = pb.solve(seed0 + k, max_nfev=max_nfev)
        except Exception:
            continue
        if c < best[0]:
            best = (c, z)
        if c < TOL:
            break
    return best[0] < TOL, best[0], best[1], pb


def unpack(z, pb):
    V, g, _ = pb.split(z)
    U = np.array([[V[pb.slot[(x, i)]] for i in range(3)] for x in range(pb.P)]).transpose(0, 2, 1)
    return U, g
