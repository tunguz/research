"""Complex contour Galerkin projection for high angular modes of a GNC continuation."""

from outward import *
from scipy.linalg import solve
from scipy.special import poch
from numpy.polynomial import Legendre
from shoot import W, POW, E, times, product, equations, SPIN
from functools import lru_cache


def frozen(tau, x):
    bg = profile(tau)
    G, B, P = (bg[k] for k in ("G", "B", "P"))
    g, b, p = G(x), B(x), P(x)
    logs = []
    for a, f in ((G, g), (B, b), (P, p)):
        d = a.deriv()(x) / f
        logs.append((d, a.deriv(2)(x) / f - d * d))
    (lg, lg1), (lb, lb1), (lp, lp1) = logs
    lg2 = G.deriv(3)(x) / g - lg**3 - 3 * lg * lg1
    f = 1 - x * x
    u = np.sqrt(f) * np.sqrt(b / g)
    lu = (-2 * x / f + lb - lg) / 2
    lu1 = (-(2 + 2 * x * x) / f**2 + lb1 - lg1) / 2
    m1 = np.zeros((len(x), 5, 5), dtype=complex)
    m2 = np.zeros_like(m1)
    for i, l, l1 in (
        (2, -lu, -lu1),
        (3, lu - lp / 2, lu1 - lp1 / 2),
        (4, lp / 2, lp1 / 2),
    ):
        m1[:, i, i] = l
        m2[:, i, i] = l1 + l * l
    m1[:, 4, 3] = np.sqrt(bg["K"]) / (g * p * u)
    m2[:, 4, 3] = -m1[:, 4, 3] * (lg + lp)
    c = np.zeros((len(x), 3, 10), dtype=complex)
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


def lower(dg):
    tmp = np.zeros(dg.shape[1:-2] + (5, 5, 5), dtype=complex)
    tmp[..., 1:3, :, :] = np.moveaxis(dg, 0, -3)
    return (tmp.swapaxes(-3, -2) + tmp.swapaxes(-3, -1) - tmp) / 2


def einstein(base_inverse, prior, term):
    g, dg, ddg = term
    p = len(prior)
    cg = lower(dg)
    dcg = np.stack([lower(t) for t in ddg])
    for i, (_, _, ai, dai) in enumerate(prior):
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


@lru_cache(None)
def contour(n, eta, N):
    """Positive angular frequencies by Cauchy projection. Use parity and conjugacy."""
    theta = (np.arange(N) + 0.5) * np.pi / (2 * N)
    x = np.cos(theta - 1j * eta)
    q = 1 - x * x
    f = np.sqrt(q)
    xx, w = roots_legendre(2 * n + 17)
    B, T, scale = [], [], []
    for s in range(3):
        ls = -s * x / q
        lsp = -s * (1 + x * x) / q**2
        orders = np.arange(2 if s else 0, n + 1, 2)
        modes = np.arange(s % 2, n + 17, 2)
        transform = (
            np.exp(-1j * modes[:, None] * theta)
            * np.exp(-modes[:, None] * eta)
            * (2 / N)
        )
        if s != 1:
            transform[0] *= 0.5
        transform /= f**s
        cv = np.cos(np.arccos(xx[:, None]) * modes)
        cols = []
        tests = []
        scales = []
        for j in orders:
            p = Legendre.basis(j).deriv(s)
            a, b, c = p(x), p.deriv()(x), p.deriv(2)(x)
            norm = np.sqrt((2 * j + 1) / (2 * poch(j - s + 1, 2 * s)))
            weight = np.exp(-eta * j)
            cols.append(
                norm
                * weight
                * f**s
                * np.array([a, b + a * ls, c + 2 * ls * b + a * (ls * ls + lsp)])
            )
            coeff = (w * p(xx) * (1 - xx * xx) ** s) @ cv
            coeff[modes < (j - s)] = 0
            tests.append((norm * coeff / weight) @ transform)
            scales.append(weight)
        C = np.stack(cols, axis=-1).transpose(1, 0, 2)
        D = np.stack(tests)
        assert np.max(abs((D @ C[:, 0, :]).real - np.eye(len(cols)))) < 1e-10
        B.append(C)
        T.append(D)
        scale.append(scales)
    return (
        x,
        [B[i] for i in SPIN],
        [T[i] for i in SPIN],
        np.concatenate([scale[i] for i in SPIN]),
    )


class Start:
    def __init__(self, tau, n, N, eta, scale, nq):
        x, self.b, self.test, self.weights = contour(n, eta, nq)
        self.frame, self.bg = frozen(tau, x)
        self.n = n
        self.x = x
        met = shoot.metric(self.frame, self.bg, 0)
        self.raw = [met]
        self.inv = np.linalg.inv(met[0])
        R, z = einstein(self.inv, [], met)
        self.prior = [z]
        A, B, C = [self.linear(j) for j in (1, 2, 3)]
        splits = np.cumsum([f.shape[-1] for f in self.b])[:-1]
        self.terms = []
        for p in range(1, N + 1):
            M = (
                (p - 2) * (p - 3) * A
                - 2 * (p - 1) * (p - 3) * B
                + (p - 1) * (p - 2) * C
            ) / 2
            src = list(shoot.metric(self.frame, 0 * self.bg, p))
            for j in range(max(p - 2, 0), p):
                sh = shoot.shifted(self.raw[j], j, p - j)
                src[1] += sh[1]
                src[2] += sh[2]
            source, _ = einstein(self.inv, self.prior, src)
            rhs = np.concatenate(
                [
                    -(test @ row).real
                    for test, row in zip(self.test, equations(source).T)
                ]
            )
            if p == 1:
                i, j = splits[3:5]
                M[i:j] = 0
                M[i:j, i:j] = np.eye(j - i)
                rhs[i:j] = 0
                rhs[i] = np.sqrt(2 / 3) * (scale - 6)
            sol = solve(M, rhs)
            self.terms.append(sol * self.weights)
            term = shoot.metric(
                self.frame, shoot.synthesize(np.split(sol, splits), self.b), p
            )
            self.raw.append(term)
            residual, tail = einstein(
                self.inv, self.prior, tuple(a + b for a, b in zip(term, src))
            )
            self.prior.append(tail)

    def linear(self, p):
        tests = np.broadcast_to(
            np.eye(30).reshape(30, 1, 3, 10), (30, len(self.x), 3, 10)
        )
        g, dg, a, da = self.prior[0]
        R, _ = einstein(
            self.inv,
            [(g, dg[:, None], a, da[:, None])],
            shoot.metric(self.frame, tests, p),
        )
        L = equations(R).reshape(3, 10, len(self.x), 10)
        return np.vstack(
            [
                np.hstack(
                    [
                        (proj @ np.einsum("jx,xjk->xk", L[:, k, :, i], b)).real
                        for k, b in enumerate(self.b)
                    ]
                )
                for i, proj in enumerate(self.test)
            ]
        )


class Continue(March):
    def __init__(self, tau, n, N=40, scale=1.25, rho=1.0, nq=None, eta=0.85):
        self.tau, self.n, self.N, self.scale, self.rho = tau, n, N, scale, rho
        self.eta = eta
        self.nq = nq or (2 * n + 12)
        self.profile = profile(tau)
        self.obj = Start(tau, n, N, eta, scale, self.nq)
        z = rho / (rho + scale)
        self.z0 = z
        k = np.arange(1, N + 1)
        self.initial = multiply(
            np.stack((z**k, k * (1 - z) * z**k)), np.asarray(self.obj.terms)
        )
        self.setgrid(2 * n + 13)

    def setcontour(self, eta):
        x, b, test, self.scalevec = contour(self.n, eta, self.nq)
        self.frame, self.bg = frozen(self.tau, x)
        self.x = x
        col = 0
        self.B = np.zeros((len(x), 3, 10, len(self.initial[0])), dtype=complex)
        self.Btest = np.zeros((len(x), 10, len(self.initial[0])), dtype=complex)
        for k, v in enumerate(b):
            self.B[:, :, k, col : col + v.shape[-1]] = v
            self.Btest[:, k, col : col + v.shape[-1]] = test[k].T
            col += v.shape[-1]
        self.B = self.B.reshape(-1, col)
        self.Btest = self.Btest.reshape(-1, col).T

    def crhs(self, s, U):
        X = U.reshape(2, -1)
        jets = self.jets(s, X)
        inv = np.linalg.inv(jets[0])
        R = einstein(inv, [], jets)[0]
        acc = np.einsum("iab,kab->ik", R, E) / inv[:, 1, 1, None]
        acc[:, 0] *= 2
        acc[:, 4:] *= 2
        return np.concatenate((X[1], (multiply(self.Btest, acc.ravel())).real))

    def run(self, end=1e5, tol=5e-13):
        chunks = []
        X = self.initial
        s0 = np.log(self.rho)
        for r, eta in [
            (2, self.eta),
            (4, 0.78 * self.eta),
            (8, 0.57 * self.eta),
            (16, 0.4 * self.eta),
            (32, 0.26 * self.eta),
            (64, 0.19 * self.eta),
            (end, 0.13 * self.eta),
        ]:
            if r <= self.rho:
                continue
            self.setcontour(eta)
            sol = solve_ivp(
                self.crhs,
                [s0, np.log(min(r, end))],
                (X / self.scalevec).ravel(),
                method="DOP853",
                rtol=tol,
                atol=tol * 1e-3,
                dense_output=True,
            )
            chunks.append((sol, self.scalevec.copy()))
            s0 = sol.t[-1]
            X = sol.y[:, -1].reshape(2, -1) * self.scalevec
            if not sol.success or r >= end:
                break
        self.setgrid(2 * self.n + 13)

        class Composite:
            t = np.concatenate([q.t for q, _ in chunks])

            def sol(self, s):
                for q, w in chunks:
                    if s <= q.t[-1] + 1e-11:
                        return (q.sol(s).reshape(2, -1) * w).ravel()
                raise ValueError("Out of range")

        self.sol = Composite()
        self.chunks = chunks
        return sol.success
