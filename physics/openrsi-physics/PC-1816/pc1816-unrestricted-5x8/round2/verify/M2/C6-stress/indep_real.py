#!/usr/bin/env python3
"""Independent numerical realizability test (verifier C6-stress; written from scratch, imports nothing
from the track).  Candidate (E, C) on P Alice settings.  Phi picture: one complex unit vector per
coincidence class; the three vectors of each setting are orthonormal; an edge (u, v) means
phi_u^* G phi_v = 0 with G = diag(e^{s0}, e^{s1}, e^{s2}) / norm, s0 = 0, |s1|, |s2| <= S enforced by
BOX BOUNDS (scipy least_squares 'trf', so the boundary is reachable, unlike a tanh map).
Residual^2 = sum of squares of real/imag parts.  Analytic Jacobian.
Numerical only."""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares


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
    return {v: reps.index(find(v)) for v in parent}, len(reps)


class Prob:
    def __init__(self, P, E, C, S=7.0):
        self.P, self.S = P, S
        slot, ns = classes(P, C)
        self.slot, self.ns = slot, ns
        self.bad = False
        cons = set()
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    a, b = slot[(x, i)], slot[(x, j)]
                    if i != j and a == b:
                        self.bad = True
                    cons.add(('I', min(a, b), max(a, b), 1.0 if i == j else 0.0))
        for u, v in E:
            a, b = slot[tuple(u)], slot[tuple(v)]
            if a == b:
                self.bad = True
            cons.add(('G', min(a, b), max(a, b), 0.0))
        self.cons = sorted(cons)
        self.n = 6 * ns + 2

    def split(self, z):
        ns = self.ns
        p = z[:3 * ns].reshape(ns, 3)
        q = z[3 * ns:6 * ns].reshape(ns, 3)
        s = np.array([0.0, z[6 * ns], z[6 * ns + 1]])
        es = np.exp(s - s.max())
        g = es / np.linalg.norm(es)
        return p, q, s, g

    def fun(self, z):
        p, q, s, g = self.split(z)
        r = []
        for kind, a, b, d in self.cons:
            w = g if kind == 'G' else np.ones(3)
            re = np.sum(w * (p[a] * p[b] + q[a] * q[b])) - d
            r.append(re)
            if a != b:
                r.append(np.sum(w * (p[a] * q[b] - q[a] * p[b])))
        return np.array(r)

    def jac(self, z):
        p, q, s, g = self.split(z)
        ns = self.ns
        rows = []
        dg = np.zeros((3, 2))
        for l in (1, 2):
            for k in range(3):
                dg[k, l - 1] = g[k] * ((1.0 if k == l else 0.0) - g[l] ** 2)
        for kind, a, b, d in self.cons:
            w = g if kind == 'G' else np.ones(3)
            row = np.zeros(self.n)
            if a == b:
                row[3 * a:3 * a + 3] += 2 * w * p[a]
                row[3 * ns + 3 * a:3 * ns + 3 * a + 3] += 2 * w * q[a]
                if kind == 'G':
                    t = p[a] * p[a] + q[a] * q[a]
                    row[6 * ns:6 * ns + 2] = t @ dg
                rows.append(row)
                continue
            row[3 * a:3 * a + 3] += w * p[b]
            row[3 * b:3 * b + 3] += w * p[a]
            row[3 * ns + 3 * a:3 * ns + 3 * a + 3] += w * q[b]
            row[3 * ns + 3 * b:3 * ns + 3 * b + 3] += w * q[a]
            if kind == 'G':
                t = p[a] * p[b] + q[a] * q[b]
                row[6 * ns:6 * ns + 2] = t @ dg
            rows.append(row)
            row = np.zeros(self.n)
            row[3 * a:3 * a + 3] += w * q[b]
            row[3 * ns + 3 * b:3 * ns + 3 * b + 3] += w * p[a]
            row[3 * ns + 3 * a:3 * ns + 3 * a + 3] -= w * p[b]
            row[3 * b:3 * b + 3] -= w * q[a]
            if kind == 'G':
                t = p[a] * q[b] - q[a] * p[b]
                row[6 * ns:6 * ns + 2] = t @ dg
            rows.append(row)
        return np.array(rows)

    def start(self, rng):
        V = rng.normal(size=(self.ns, 3)) + 1j * rng.normal(size=(self.ns, 3))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        s = rng.uniform(-self.S * 0.9, self.S * 0.9, size=2)
        return np.concatenate([V.real.ravel(), V.imag.ravel(), s])

    def solve(self, rng, max_nfev=3000):
        z0 = self.start(rng)
        lo = np.full(self.n, -np.inf)
        hi = np.full(self.n, np.inf)
        lo[-2:] = -self.S
        hi[-2:] = self.S
        res = least_squares(self.fun, z0, jac=self.jac, bounds=(lo, hi), method='trf',
                            ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        return float(np.sum(res.fun ** 2)), res.x


def test(P, E, C, starts, seed, S=7.0, max_nfev=3000, tol=1e-20):
    pb = Prob(P, E, C, S)
    if pb.bad:
        return {'bad': True}
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    for k in range(starts):
        try:
            c, z = pb.solve(rng, max_nfev)
        except Exception as ex:  # noqa: BLE001
            continue
        if c < best[0]:
            best = (c, z)
        if c < tol:
            break
    out = {'bad': False, 'res2': best[0], 'starts_run': k + 1}
    if best[1] is not None:
        _, _, s, g = pb.split(best[1])
        out['s'] = [float(t) for t in s]
        out['g_ratio'] = float(g.max() / g.min())
        out['at_bound'] = bool(np.max(np.abs(s)) > S - 1e-6)
    return out


def control_instance(P, rng, S=7.0, n_extra=2):
    """Positive control: build an explicitly realizable configuration (random G, random bases with
    a forced cross-setting coincidence and forced orthogonalities), return (E, C) actually satisfied."""
    s = np.array([0.0] + list(rng.uniform(-3, 3, size=2)))
    g = np.exp(s)
    G = np.diag(g)
    phis = {}
    for x in range(P):
        if x == 1:
            v0 = phis[(0, 0)].copy()            # coincidence (1,0) ~ (0,0)
        else:
            prev = [phis[k] for k in phis if k[0] != x]
            if len(prev) >= 2:
                a, b = (prev[t] for t in rng.choice(len(prev), 2, replace=False))
                v0 = np.conj(np.cross(G @ a, G @ b))   # v0^* G a = v0^* G b = 0
            else:
                v0 = rng.normal(size=3) + 1j * rng.normal(size=3)
        v0 = v0 / np.linalg.norm(v0)
        # second vector: orthonormal to v0 and G-orthogonal to one previous vector if possible
        prev = [phis[k] for k in phis if k[0] != x]
        if prev:
            c = prev[rng.integers(len(prev))]
            # v1 in v0^perp with v1^* G c = 0: v1 = conj(cross(v0', Gc')) solves both
            v1 = np.conj(np.cross(v0, G @ c))      # v1^* v0 = 0 and v1^* G c = 0
        else:
            v1 = rng.normal(size=3) + 1j * rng.normal(size=3)
        v1 = v1 - (np.vdot(v0, v1)) * v0
        v1 = v1 / np.linalg.norm(v1)
        v2 = np.conj(np.cross(v0, v1))
        v2 = v2 / np.linalg.norm(v2)
        for i, v in enumerate((v0, v1, v2)):
            phis[(x, i)] = v
    E, C = [], []
    keys = sorted(phis)
    for ii, u in enumerate(keys):
        for v in keys[ii + 1:]:
            if u[0] == v[0]:
                continue
            if abs(np.vdot(phis[u], G @ phis[v])) < 1e-9:
                E.append((u, v))
            if abs(abs(np.vdot(phis[u], phis[v])) - 1) < 1e-9:
                C.append((u, v))
    return E, C


if __name__ == '__main__':
    pass
