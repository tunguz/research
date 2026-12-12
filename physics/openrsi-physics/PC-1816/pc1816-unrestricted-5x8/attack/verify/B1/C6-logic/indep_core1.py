#!/usr/bin/env python3
"""Independent re-derivation of the P4 core 1 certificate (claim C6), written from scratch.

Part A (exact, sympy): derive the vertex expressions directly from the core's edge list using
plain linear algebra in the K-orthonormal coordinates of setting 3 (B = matrix of K there), compute
  r0 = (2,0)^* K (2,1)           (setting-2 orthogonality)
  r2 = (0,2)^* (2,2)             (edge (0,2)-(2,2))
with the same positive normalisations as the certificate, compare them with the polynomials stored
in certificates/P4_core001.json, and check the identity exactly as stated in the claim text.

Part B (numeric): check the coordinate conventions a^* K^m b = a_vec^* N^(m-1) b_vec, N Hermitian PD,
and check every geometric step of the derivation coordinate-free (random PD K, random K-orthonormal
setting 3), i.e. that the coordinate expressions are proportional to the vectors forced by the edges.
"""
import json
import os
import sys

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, '../../../exact/certify/certificates/P4_core001.json')
STATE = os.path.join(HERE, '../../../../nonmax/results/cegar_P4B11_state.json')

d0, d1, d2, a01, b01, a02, b02, a12, b12 = sp.symbols('d0 d1 d2 a01 b01 a02 b02 a12 b12', real=True)
VARS = [d0, d1, d2, a01, b01, a02, b02, a12, b12]


class CP:
    """complex polynomial = (re, im) pair of real sympy Polys over QQ in the 9 real variables."""
    def __init__(self, re, im=0):
        self.re = re if isinstance(re, sp.Poly) else sp.Poly(re, *VARS, domain='QQ')
        self.im = im if isinstance(im, sp.Poly) else sp.Poly(im, *VARS, domain='QQ')

    def __add__(self, o):
        return CP(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return CP(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return CP(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return CP(self.re, -self.im)

    def is_zero(self):
        return self.re.is_zero and self.im.is_zero

    def divexact(self, p):
        q1, r1 = sp.div(self.re, p)
        q2, r2 = sp.div(self.im, p)
        assert r1.is_zero and r2.is_zero, 'inexact division'
        return CP(q1, q2)


ZERO, ONE = CP(0), CP(1)
B01, B02, B12 = CP(a01, b01), CP(a02, b02), CP(a12, b12)
B = [[CP(d0), B01, B02], [B01.conj(), CP(d1), B12], [B02.conj(), B12.conj(), CP(d2)]]


def mat_vec(M, v):
    return [M[r][0] * v[0] + M[r][1] * v[1] + M[r][2] * v[2] for r in range(3)]


def mat_mul(M, N):
    return [[M[r][0] * N[0][c] + M[r][1] * N[1][c] + M[r][2] * N[2][c] for c in range(3)] for r in range(3)]


def adjugate(M):
    def mnr(r1, r2, c1, c2):
        return M[r1][c1] * M[r2][c2] - M[r1][c2] * M[r2][c1]
    cof = [[None] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rr = [i for i in range(3) if i != r]; cc = [i for i in range(3) if i != c]
            m = mnr(rr[0], rr[1], cc[0], cc[1])
            cof[r][c] = m if (r + c) % 2 == 0 else ZERO - m
    return [[cof[c][r] for c in range(3)] for r in range(3)]


adjB = adjugate(B)
detCP = B[0][0] * adjB[0][0] + B[0][1] * adjB[1][0] + B[0][2] * adjB[2][0]
assert detCP.im.is_zero
detB = detCP.re
e = [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]]


def cross(x, y):
    return [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]


def conjv(x):
    return [c.conj() for c in x]


def herm(x, y):
    return x[0].conj() * y[0] + x[1].conj() * y[1] + x[2].conj() * y[2]


def part_A():
    core = json.load(open(STATE))['cores'][1]
    E = {frozenset((tuple(u), tuple(v))) for u, v in core}
    print('core 1 edges:', sorted(tuple(sorted((tuple(u), tuple(v)))) for u, v in core))

    def edge(u, v):
        assert frozenset((u, v)) in E, (u, v)

    # (2,0) _|_ (3,1),(3,2) [edges]; K(3,0) _|_ (3,1),(3,2) [setting 3]  =>  (2,0) ~ K(3,0) -> B e0
    edge((2, 0), (3, 1)); edge((2, 0), (3, 2))
    V20 = mat_vec(B, e[0])
    # (2,1) _|_ (3,0),(3,1)  =>  (2,1) ~ K(3,2) -> B e2
    edge((2, 1), (3, 0)); edge((2, 1), (3, 1))
    V21 = mat_vec(B, e[2])
    # (1,2) _|_ (3,0),(3,2)  =>  (1,2) ~ K(3,1) -> B e1
    edge((1, 2), (3, 0)); edge((1, 2), (3, 2))
    V12 = mat_vec(B, e[1])
    # K(2,2) _|_ (2,0),(2,1) [setting 2]; (3,1) _|_ (2,0),(2,1) [edges]  =>  (2,2) ~ K^-1 (3,1) -> adj(B) e1
    edge((2, 0), (3, 1)); edge((2, 1), (3, 1))
    V22 = mat_vec(adjB, e[1])
    # (1,1): K-orth to (1,2) (coords: v^* V12 = 0), _|_ (2,1) (coords: v^* adj(B) V21 = det v^* e2 = 0)
    edge((1, 1), (2, 1))
    V11raw = conjv(cross(V12, mat_vec(adjB, V21)))
    V11 = [c.divexact(detB) for c in V11raw]
    # (1,0): K-orth to (1,1),(1,2)
    V10 = conjv(cross(V11, V12))
    # (0,2): _|_ (1,0), (3,0)  (coords: v^* adj(B) V10 = 0, v^* adj(B) e0 = 0)
    edge((0, 2), (1, 0)); edge((0, 2), (3, 0))
    V02raw = conjv(cross(mat_vec(adjB, V10), mat_vec(adjB, e[0])))
    V02 = [c.divexact(detB) for c in V02raw]
    # residuals
    r0 = herm(V20, V21)                     # (2,0)^* K (2,1) -> V20^* N^0 V21
    edge((0, 2), (2, 2))
    r2 = herm(V02, mat_vec(adjB, V22)).divexact(detB)   # (0,2)^*(2,2) -> V02^* adj(B) V22 / det
    used = {frozenset(p) for p in [((2, 0), (3, 1)), ((2, 0), (3, 2)), ((2, 1), (3, 0)), ((2, 1), (3, 1)),
                                    ((1, 2), (3, 0)), ((1, 2), (3, 2)), ((1, 1), (2, 1)), ((0, 2), (1, 0)),
                                    ((0, 2), (3, 0)), ((0, 2), (2, 2))]}
    print('edges used == core edges:', used == E)

    cert = json.load(open(CERT))

    def load(poly):
        re_, im_ = 0, 0
        for m, a, b in poly:
            mono = sp.Integer(1)
            for v, k in zip(VARS, m):
                mono *= v ** k
            re_ += sp.Rational(a) * mono
            im_ += sp.Rational(b) * mono
        return CP(re_, im_)

    def load_expr(expr):
        return [load(c) if c else ZERO for c in expr]

    # compare vertex expressions too
    ex = {tuple(s['v']): s for s in cert['expressions']}
    for name, mine in [((2, 0), V20), ((2, 1), V21), ((1, 2), V12), ((2, 2), V22), ((1, 1), V11), ((1, 0), V10), ((0, 2), V02)]:
        theirs = load_expr(ex[name]['expr'])
        print(f'vertex {name}: certificate expression == mine:', all((a - b).is_zero() for a, b in zip(mine, theirs)),
              '| rule', ex[name]['rule'], 'removed', ex[name]['removed'])
    cr = [load(r['poly']) for r in cert['residuals']]
    B2 = mat_mul(B, B)
    print('cert residual 0 == r0 :', (cr[0] - r0).is_zero(), '| r0 == (B^2)_02 :', (r0 - B2[0][2]).is_zero())
    print('cert residual 1 == conj(r0) :', (cr[1] - r0.conj()).is_zero())
    print('cert residual 2 == r2 :', (cr[2] - r2).is_zero())
    print('r2 total degree:', max(r2.re.total_degree(), r2.im.total_degree()))
    # hand form of r2 (derived on paper): (d1^2+|B01|^2) m02 + d1 B01 B12 B20 - d0 d1 |B12|^2
    hand = CP((d1 ** 2 + a01 ** 2 + b01 ** 2) * (d0 * d2 - a02 ** 2 - b02 ** 2) - d0 * d1 * (a12 ** 2 + b12 ** 2)) \
        + CP(d1) * B01 * B12 * B02.conj()
    print('r2 == hand form (d1^2+|B01|^2) m02 + d1 B01 B12 B20 - d0 d1 |B12|^2 :', (r2 - hand).is_zero())

    lhs = CP(d1 * a02) * CP(r0.re) + CP(d1 * b02) * CP(r0.im) + CP(r2.re)
    m01 = d0 * d1 - a01 ** 2 - b01 ** 2
    absB01, absB02 = a01 ** 2 + b01 ** 2, a02 ** 2 + b02 ** 2
    rhs = CP(d1) * CP(detB) + CP(m01 * absB02 + d1 * d2 * (absB01 + absB02) + d0 * d2 * absB01)
    print('claimed identity d1 a02 Re r0 + d1 b02 Im r0 + Re r2 = d1 det B + m01|B02|^2 + d1 d2(|B01|^2+|B02|^2) + d0 d2|B01|^2 holds exactly :',
          (lhs - rhs).is_zero())
    # sanity: the identity is not trivially true for a perturbed RHS
    print('control (drop the m01|B02|^2 term) fails as expected :', not (lhs - (rhs - CP(m01 * absB02))).is_zero())
    return dict(r0=r0, r2=r2)


# ---------------------------------------------------------------- numeric, coordinate-free
def rand_pd(rng, cond=1.0):
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, _ = np.linalg.qr(A)
    ev = np.exp(rng.uniform(-cond, cond, size=3))
    return Q @ np.diag(ev) @ Q.conj().T


def null_std(*vs):
    """unit vector u with u^* v = 0 for the given (two) vectors."""
    M = np.array([np.conj(v) for v in vs])
    _, _, Vh = np.linalg.svd(M)
    return Vh[-1].conj()


def prop(x, y):
    """|cos| between x and y (1 means parallel)."""
    return abs(np.vdot(x, y)) / (np.linalg.norm(x) * np.linalg.norm(y))


def part_B(rng, trials=200):
    worst_conv = 0.0
    worst_par = 1.0
    for _ in range(trials):
        K = rand_pd(rng, 2.0)
        # K-orthonormal basis F of setting 3
        Fr = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        L = np.linalg.cholesky(K)            # K = L L^*
        Q, _ = np.linalg.qr(L.conj().T @ Fr)  # columns orthonormal
        F = np.linalg.solve(L.conj().T, Q)   # F^* K F = Q^* Q = I
        assert np.allclose(F.conj().T @ K @ F, np.eye(3))
        N = np.linalg.solve(F, K @ F)
        assert np.allclose(N, N.conj().T) and np.all(np.linalg.eigvalsh((N + N.conj().T) / 2) > 0)
        # convention a^* K^m b = a_vec^* N^(m-1) b_vec
        for m in range(-2, 4):
            av = rng.normal(size=3) + 1j * rng.normal(size=3)
            bv = rng.normal(size=3) + 1j * rng.normal(size=3)
            a, b = F @ av, F @ bv
            lhs = np.vdot(a, np.linalg.matrix_power(K, m) @ b) if m >= 0 else \
                np.vdot(a, np.linalg.matrix_power(np.linalg.inv(K), -m) @ b)
            Nm = np.linalg.matrix_power(N, m - 1) if m >= 1 else np.linalg.matrix_power(np.linalg.inv(N), 1 - m)
            rhs = np.vdot(av, Nm @ bv)
            worst_conv = max(worst_conv, abs(lhs - rhs) / (1 + abs(lhs)))
        # coordinate-free construction of the vertices forced by the edges (except the 2 residual relations)
        f0, f1, f2 = F[:, 0], F[:, 1], F[:, 2]
        x20 = null_std(f1, f2)
        x21 = null_std(f0, f1)
        x12 = null_std(f0, f2)
        # (2,2) := vector with K(2,2) _|_ (2,0),(2,1); i.e. (2,2)^* K x20 = 0 = (2,2)^* K x21
        x22 = null_std(K @ x20, K @ x21)
        x11 = null_std(K @ x12, x21)
        x10 = null_std(K @ x11, K @ x12)
        x02 = null_std(x10, f0)
        Fi = np.linalg.inv(F)
        Bn = N
        adj = np.linalg.det(Bn) * np.linalg.inv(Bn)
        e0, e1, e2 = np.eye(3)
        c20 = Bn @ e0; c21 = Bn @ e2; c12 = Bn @ e1
        c11 = np.conj(np.cross(c12, e2)); c10 = np.conj(np.cross(c11, c12))
        c02 = np.conj(np.cross(adj @ c10, adj @ e0))
        # proportionality of coordinate expressions with actual coordinates
        pars = [prop(Fi @ x20, c20), prop(Fi @ x21, c21), prop(Fi @ x12, c12), prop(Fi @ x11, c11),
                prop(Fi @ x10, c10), prop(Fi @ x02, c02)]
        worst_par = min(worst_par, min(pars))
        # (2,2): the certificate uses (2,2) ~ K^-1 (3,1), valid only when setting 2 is K-orthogonal
        # (r0 = 0); here check instead the perp step itself: K^-1 f1 is K-orthogonal to x20, x21
        y = np.linalg.solve(K, f1)
        assert abs(np.vdot(y, K @ x20)) < 1e-9 * np.linalg.norm(y) * np.linalg.norm(x20) * 10 + 1e-9
        assert abs(np.vdot(y, K @ x21)) < 1e-9 * np.linalg.norm(y) * np.linalg.norm(x21) * 10 + 1e-9
    print(f'numeric: worst convention error {worst_conv:.2e}; worst |cos| (1 = parallel) {worst_par:.12f}')


if __name__ == '__main__':
    out = part_A()
    part_B(np.random.default_rng(1))
