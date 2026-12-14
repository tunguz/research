"""Stationary vacuum radial Taylor calculations in an affine Gaussian null chart.

Units Ric = -g.  See shoot.md.  This first computes the nonlinear source from
all previous orders, then solves the projected linear system for the new order.
No symbolic radial ansatz beyond Gaussian null gauge is used.
"""

from pathlib import Path
import sys
import numpy as np
from scipy.linalg import solve
from scipy.special import eval_jacobi, poch, roots_legendre

HERE = Path(__file__).resolve().parent
SPECTRUM = HERE.parent.parent / "spectrum"
sys.path.insert(0, str(SPECTRUM))
from backgrounds import load

CASES = {
    -6: ("n1_-6_N64", "audit_profiles.json"),
    4: ("n1_4_N80", "fourier_profiles.json"),
    0: ("n1_0", "profiles.json"),
}
# Variables F, h_x, h_2, h_1, trace, T_0, T_02, T_12, T_+, T_cross.
SPIN = (0, 1, 1, 0, 0, 0, 1, 1, 2, 2)
# Time, affine radius, angular directions in the locally normalized chart.
DIMS = np.array([1, -1, 0, 0, 0])
POW = DIMS[:, None] + DIMS[None, :]
ANG = (DIMS == 0).astype(int)
W = ANG[:, None] + ANG[None, :]
E = np.zeros((10, 5, 5))
for k, (i, j) in enumerate(((0, 0), (0, 2), (0, 3), (0, 4))):
    E[k, i, j] = E[k, j, i] = 1
E[4, 2:, 2:] = np.eye(3) / np.sqrt(3)
E[5, 2:, 2:] = np.diag([-1, -1, 2]) / np.sqrt(6)
E[8, 2:, 2:] = np.diag([1, -1, 0]) / np.sqrt(2)
for k, i, j in ((6, 2, 4), (7, 3, 4), (9, 2, 3)):
    E[k, i, j] = E[k, j, i] = 1 / np.sqrt(2)


def horizon(tau, x):
    name, path = CASES[tau]
    bg = load(name, SPECTRUM / path)
    G, B, P = (bg[t] for t in ("G", "B", "P"))
    g, b, p = G(x), B(x), P(x)
    g1, g2, g3 = (G.deriv(i)(x) for i in (1, 2, 3))
    lg, lb, lp = g1 / g, B.deriv()(x) / b, P.deriv()(x) / p
    lg1, lb1, lp1 = g2 / g - lg**2, B.deriv(2)(x) / b - lb**2, P.deriv(2)(x) / p - lp**2
    lg2 = g3 / g - lg**3 - 3 * lg * lg1
    f = 1 - x * x
    u = np.sqrt(f * b / g)
    lu = (-2 * x / f + lb - lg) / 2
    lu1 = (-2 * (1 + x * x) / f**2 + lb1 - lg1) / 2
    # Angular frame change M(x) = e(x) e(x_*)^-1. M(x_*) = identity.
    m1 = np.zeros((len(x), 5, 5))
    m2 = np.zeros_like(m1)
    for i, a, a1 in ((2, -lu, -lu1), (3, lu - lp / 2, lu1 - lp1 / 2), (4, lp / 2, lp1 / 2)):
        m1[:, i, i] = a
        m2[:, i, i] = a1 + a * a
    m1[:, 4, 3] = np.sqrt(bg["K"]) / (g * p * u)
    m2[:, 4, 3] = -m1[:, 4, 3] * (lg + lp)
    c = np.zeros((len(x), 3, 10))
    c[:, 0, 4] = np.sqrt(3)
    c[:, 0, 1] = -u * lg
    c[:, 1, 1] = -u * (lu * lg + lg1)
    c[:, 2, 1] = -u * ((lu1 + lu * lu) * lg + 2 * lu * lg1 + lg2)
    for i, a, l, l1 in (
        (3, np.sqrt(p) / g, lp / 2 - lg, lp1 / 2 - lg1),
        (0, p / g**2, lp - 2 * lg, lp1 - 2 * lg1),
        (0, -1 / g, -lg, -lg1),
    ):
        c[:, 0, i] += a
        c[:, 1, i] += a * l
        c[:, 2, i] += a * (l1 + l * l)
    return (u, m1, m2), c


def metric(frame, jet, order):
    """Actual metric and derivatives at formal rho=1, for a single Taylor term."""
    u, m1, m2 = frame
    g, gx, gxx = np.einsum("...xjk,kab->j...xab", jet, E)
    if order == 0:
        g[..., 0, 1] = g[..., 1, 0] = 1
    t1 = m1.swapaxes(-2, -1)
    t2 = m2.swapaxes(-2, -1)
    m = u[:, None, None]
    dx = m * (gx + t1 @ g + g @ m1)
    dxx = m * m * (gxx + t2 @ g + g @ m2 + 2 * (t1 @ gx + gx @ m1 + t1 @ g @ m1))
    r = POW + order
    # Store only the two nonzero derivative directions rho, x.
    return (
        g,
        np.stack((r * g, dx)),
        np.stack((np.stack((r * (r - 1) * g, r * dx)), np.stack((r * dx, dxx)))),
    )


def shifted(term, j, k):
    """Contribution of term j to derivatives at order j+k in compact coordinates."""
    g, dg, ddg = term
    z = np.zeros_like(g)
    a, b = j + POW, W - j
    dx, dxx = dg[1], ddg[1, 1]
    if k == 1:
        mix = (b - a) * dx
        return z, np.stack((b * g, -dx)), np.array([[2 * a * b * g, mix], [mix, -2 * dxx]])
    if k == 2:
        mix = -b * dx
        return z, np.stack((z, z)), np.array([[b * (b - 1) * g, mix], [mix, dxx]])
    raise ValueError(k)


def lower(dg):
    tmp = np.zeros(dg.shape[1:-2] + (5, 5, 5))
    tmp[..., 1:3, :, :] = np.moveaxis(dg, 0, -3)
    return (tmp.swapaxes(-3, -2) + tmp.swapaxes(-3, -1) - tmp) / 2


def times(a, b):
    return (a @ b.reshape(b.shape[:-3] + (5, 25))).reshape(
        np.broadcast_shapes(a.shape[:-2], b.shape[:-3]) + (5, 5, 5)
    )


def product(a, b):
    return np.einsum("...iik,...kbc->...bc", a, b) - np.einsum("...ick,...kbi->...bc", a, b)


def einstein(base_inverse, prior, term):
    """Taylor coefficient of Ric+g, first computing the connection and its derivative."""
    g, dg, ddg = term
    p = len(prior)
    cg = lower(dg)
    dcg = np.stack([lower(t) for t in ddg])
    for i, (gi, dgi, ai, dai) in enumerate(prior):
        gj, dgj = (g, dg) if i == 0 else prior[p - i][:2]
        cg -= times(gj, ai)
        dcg -= times(gj, dai) + times(dgj, ai)
    a = times(base_inverse, cg)
    da = times(base_inverse, dcg - times(prior[0][1] if p else dg, a))
    R = g + da[0, ..., 1, :, :] + da[1, ..., 2, :, :]
    R[..., 1:3] -= np.moveaxis(np.einsum("...aia->...i", da), 0, -1)
    if p:
        R += product(prior[0][2], a) + product(a, prior[0][2])
        for i in range(1, p):
            R += product(prior[i][2], prior[p - i][2])
    else:
        R += product(a, a)
    return R, (g, dg, a, da)


def equations(R):
    """Select rho-v, rho-i, rho-rho and trace-free ij equations."""
    a = np.einsum("...ij,kij->...k", R, E)
    a[..., 0] = R[..., 1, 0]
    a[..., 1:4] = R[..., 1, 2:]
    a[..., 4] = R[..., 1, 1]
    return a


def basis(x, n):
    """Normalized, reflection-even, regular tensor harmonics with two ordinary x derivatives."""
    out = []
    for s in range(3):
        f = 1 - x * x
        ls = -s * x / f
        lsp = -s * (1 + x * x) / f**2
        rows = []
        for j in range(0 if s == 0 else 2, n + 1, 2):
            a, b, c = (
                eval_jacobi(j - k, k, k, x) * poch(j + 1, k) / 2**k if j >= k else np.zeros_like(x)
                for k in range(s, s + 3)
            )
            scale = f ** (s / 2) / np.sqrt(2 * poch(j - s + 1, 2 * s) / (2 * j + 1))
            rows.append(scale * np.stack((a, b + ls * a, c + 2 * ls * b + (ls**2 + lsp) * a)))
        out.append(np.stack(rows, axis=-1).transpose(1, 0, 2))
    return [out[s] for s in SPIN]


def synthesize(coeff, b):
    return np.stack([h @ a for a, h in zip(coeff, b)], axis=-1)


class Recurrence:
    def __init__(self, tau, n, nq=None, scale=0):
        self.scale = scale
        x, self.w = roots_legendre(nq or (2 * n + 13))
        self.x, self.n, self.tau = x, n, tau
        self.frame, self.bg = horizon(tau, x)
        self.b = basis(x, n)
        self.splits = np.cumsum([f.shape[-1] for f in self.b])[:-1]
        self.test = [(b[:, 0, :] * self.w[:, None]).T for b in self.b]
        met = metric(self.frame, self.bg, 0)
        self.raw = [met]
        self.inv = np.linalg.inv(met[0])
        R, z = einstein(self.inv, [], met)
        self.prior = [z]
        self.coeff = []
        self.matrices = [self.linear(j) for j in (1, 2, 3)]
        self.horizon_defect = np.max(abs(R))

    def linear(self, p):
        # 30 pointwise test directions, ten per jet component.
        tests = np.broadcast_to(np.eye(30).reshape(30, 1, 3, 10), (30, len(self.x), 3, 10))
        g, dg, a, da = self.prior[0]
        R, _ = einstein(self.inv, [(g, dg[:, None], a, da[:, None])], metric(self.frame, tests, p))
        L = equations(R).reshape(3, 10, len(self.x), 10)
        blocks = []
        for i, proj in enumerate(self.test):
            blocks.append(
                np.hstack(
                    [
                        np.einsum("ax,xk->ak", proj, np.einsum("jx,xjk->xk", L[:, k, :, i], b))
                        for k, b in enumerate(self.b)
                    ]
                )
            )
        return np.vstack(blocks)

    def step(self):
        p = len(self.prior)
        A, B, C = self.matrices
        # Dependence on radial power is quadratic, with analytically known trace row.
        M = ((p - 2) * (p - 3) * A - 2 * (p - 1) * (p - 3) * B + (p - 1) * (p - 2) * C) / 2
        src = list(metric(self.frame, 0 * self.bg, p))
        if self.scale:
            for j in range(max(p - 2, 0), p):
                sh = shifted(self.raw[j], j, p - j)
                src[1] += sh[1]
                src[2] += sh[2]
        source, _ = einstein(self.inv, self.prior, src)
        rows = equations(source).T
        rhs = np.concatenate(
            [-np.einsum("ax,x->a", test, row) for test, row in zip(self.test, rows)]
        )
        if p == 1:
            i, j = self.splits[3:5]
            M[i:j] = 0
            M[i:j, i:j] = np.eye(j - i)
            rhs[i:j] = 0
            rhs[i] = np.sqrt(2 / 3) * ((self.scale - 6) if self.scale else 1)
        coeff = np.split(solve(M, rhs), self.splits)
        term = metric(self.frame, synthesize(coeff, self.b), p)
        self.raw.append(term)
        residual, tail = einstein(self.inv, self.prior, tuple(a + b for a, b in zip(term, src)))
        self.prior.append(tail)
        self.coeff.append(coeff)
        return np.max(abs(residual)), np.max(abs(term[0])), np.max(abs(np.concatenate(coeff)))

    def extend(self, count, verbose=False):
        for _ in range(len(self.coeff), count):
            vals = self.step()
            if verbose:
                print(len(self.coeff), *vals, flush=True)
        return self
