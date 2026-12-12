#!/usr/bin/env python3
"""Independent re-check of claim C8 (core 342 of A3's 5x8 loop).

Own derivation (not the track's code).  Core 342 edges (Alice settings A..E = 0..4,
outcomes 0..2; edge u~v means phi_u^* G phi_v = 0, G = diag(g), Alice bases orthonormal):

  A1C1 A1E1 A2B1 A2D0 A2D1 B1C1 B1D1 B2E0 B2E1 C0E1 C0E2 C1D2 D0E0 D1E1

Pole rule (exact): G A2 is orthogonal to D0, D1 so A2 ~ K D2 (K = G^-1); likewise
B2 ~ K E2 and C0 ~ K E0.  Then every edge reduces to conditions on the two bases D, E:
    b ~ conj(D2 x G D1)       (B1: orthogonal to D2 [edge A2B1] and G-orth. to D1 [B1D1])
    c ~ conj(K E0 x G D2)     (C1: orth. to C0 ~ K E0, G-orth. to D2 [C1D2])     generic case
    a ~ conj(K D2 x G E1)     (A1: orth. to A2 ~ K D2, G-orth. to E1 [A1E1])    generic case
    r1 = D0^* G E0   r2 = D1^* G E1   r3 = b^* K E2 (B1 orth. B2)
    r4 = b^* G c (B1C1)   r5 = c^* G a (A1C1)
The generic case needs K E0 not parallel to G D2 and K D2 not parallel to G E1 (else c or a is
free in a plane); |c|, |a| (unit inputs) are reported so degenerate limits are visible.
"""
import json
import sys

import numpy as np
from scipy.optimize import least_squares

EDGES = [((0, 1), (2, 1)), ((0, 1), (4, 1)), ((0, 2), (1, 1)), ((0, 2), (3, 0)), ((0, 2), (3, 1)),
         ((1, 1), (2, 1)), ((1, 1), (3, 1)), ((1, 2), (4, 0)), ((1, 2), (4, 1)), ((2, 0), (4, 1)),
         ((2, 0), (4, 2)), ((2, 1), (3, 2)), ((3, 0), (4, 0)), ((3, 1), (4, 1))]


def unit(v):
    return v / np.linalg.norm(v)


def polar(M):
    W, _, Vh = np.linalg.svd(M)
    return W @ Vh


def unitaries(p):
    """18*2 real -> two unitaries via polar factor of complex 3x3 matrices."""
    M = (p[:18] + 1j * p[18:36]).reshape(2, 3, 3)
    return polar(M[0]), polar(M[1])


def reduced(D, E, g):
    G = g
    K = 1.0 / g
    D0, D1, D2 = D[:, 0], D[:, 1], D[:, 2]
    E0, E1, E2 = E[:, 0], E[:, 1], E[:, 2]
    b = np.conj(np.cross(D2, unit(G * D1)))
    nb = np.linalg.norm(b)
    c = np.conj(np.cross(unit(K * E0), unit(G * D2)))
    nc = np.linalg.norm(c)
    a = np.conj(np.cross(unit(K * D2), unit(G * E1)))
    na = np.linalg.norm(a)
    b, c, a = b / nb, c / nc, a / na
    r = np.array([np.vdot(D0, G * E0), np.vdot(D1, G * E1), np.vdot(b, unit(K * E2)),
                  np.vdot(b, G * c), np.vdot(c, G * a)])
    return r, (b, c, a), (nb, nc, na)


def full_from_reduced(D, E, g):
    """Build all five Alice bases; return list of 3x3 unitaries (columns = outcomes)."""
    K = 1.0 / g
    _, (b, c, a), _ = reduced(D, E, g)
    A2 = unit(K * D[:, 2])
    A1 = a - np.vdot(A2, a) * A2
    A1 = unit(A1)
    A0 = np.conj(np.cross(A1, A2))
    B2 = unit(K * E[:, 2])
    B1 = unit(b - np.vdot(B2, b) * B2)
    B0 = np.conj(np.cross(B1, B2))
    C0 = unit(K * E[:, 0])
    C1 = unit(c - np.vdot(C0, c) * C0)
    C2 = np.conj(np.cross(C0, C1))
    U = [np.stack([A0, A1, A2], 1), np.stack([B0, B1, B2], 1), np.stack([C0, C1, C2], 1), D, E]
    return U


def full_check(U, g, edges=EDGES):
    """Max |phi_u^* G phi_v| over the edges and max orthonormality defect (own checker)."""
    em = max(abs(np.vdot(U[x][:, i], g * U[y][:, j])) for (x, i), (y, j) in edges)
    od = max(np.max(np.abs(u.conj().T @ u - np.eye(3))) for u in U)
    return float(em), float(od)


def amps_to_g(s2, s3):
    return np.array([1.0, s2 * s2, s3 * s3])


def res_fixed(p, g):
    D, E = unitaries(p)
    r, _, _ = reduced(D, E, g)
    out = np.zeros(36)
    out[:5] = r.real
    out[5:10] = r.imag
    return out


def solve_fixed(g, rng, nfev=4000, p0=None, method='lm'):
    if p0 is None:
        p0 = rng.normal(size=36)
    sol = least_squares(res_fixed, p0, args=(g,), method=method, xtol=1e-15, ftol=1e-15, gtol=1e-15,
                        max_nfev=nfev)
    D, E = unitaries(sol.x)
    r, _, n = reduced(D, E, g)
    return float(np.sum(np.abs(r) ** 2)), sol.x, n


if __name__ == '__main__':
    # self-test: read core 342 from the track's state file and compare with EDGES
    st = json.load(open(sys.argv[1]))
    C = [tuple(map(tuple, e)) for e in st['cores'][342]]
    assert sorted(C) == sorted(EDGES), (C, EDGES)
    print('core 342 edges match the hard-coded list')
