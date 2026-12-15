"""Nonlinear GNC angular Galerkin continuation from an inner Taylor series."""

from pathlib import Path
import sys
import numpy as np
from scipy.special import roots_legendre
from scipy.integrate import solve_ivp
from functools import lru_cache

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "nonlinear"), str(HERE.parents[1] / "spectrum")]
import shoot, axes, backgrounds


def multiply(A, B):
    # Some Accelerate builds retain stale floating-point exception flags.
    with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
        C = A @ B
    if not np.all(np.isfinite(C)):
        raise ArithmeticError("Nonfinite matrix product")
    return C


@lru_cache(None)
def profile(tau, folder=HERE):
    if tau not in shoot.CASES:
        name = "new_" + str(tau)
        path = folder / (name + ".json")
        if not path.exists():
            _, data = backgrounds.generate((name, 1, str(tau), "0", 40))
            backgrounds.save({name: data}, path)
        shoot.CASES[tau] = (name, path)
        import json

        axes._source()[tau] = (name, json.loads(path.read_text())[name])
    return shoot.load(shoot.CASES[tau][0], shoot.SPECTRUM / shoot.CASES[tau][1])


def atlas(tau, x):
    fr, bg = shoot.horizon(tau, x)
    u = fr[0]
    h = axes.horizon(tau, x)
    L, D, p = h["ell"], h["D"], np.sqrt(h["P"])
    A = np.zeros((len(x), 5, 5))
    A[:, 0, 0] = 4
    A[:, 1, 1] = 1
    A[:, 2, 2] = 1 / u
    A[:, 3, 4] = L * u / p
    A[:, 4, 3] = L * D * p
    A[:, 4, 4] = L * D * p * h["C"]
    return A


class March:
    def __init__(self, tau, n, N=38, scale=1.25, rho=1.0, nq=None):
        self.tau, self.n, self.N, self.scale, self.rho = tau, n, N, scale, rho
        self.profile = profile(tau)
        self.obj = shoot.Recurrence(tau, n, scale=scale).extend(N)
        z = rho / (rho + scale)
        self.z0 = z
        terms = np.array([np.concatenate(a) for a in self.obj.coeff])
        k = np.arange(1, N + 1)
        self.initial = multiply(np.stack((z**k, k * (1 - z) * z**k)), terms)
        self.setgrid(nq or 2 * n + 13)

    def setgrid(self, nq):
        x, self.w = roots_legendre(nq)
        self.x = x
        self.frame, self.bg = shoot.horizon(self.tau, x)
        base = shoot.basis(x, self.n)
        self.B = np.zeros((len(x), 3, 10, len(self.initial[0])))
        col = 0
        for k, b in enumerate(base):
            self.B[:, :, k, col : col + b.shape[-1]] = b
            col += b.shape[-1]
        self.B = self.B.reshape(-1, col)
        self.Btest = self.B.reshape(len(x), 3, 10, -1)[:, 0].copy().reshape(
            -1, col
        ).T * np.repeat(self.w, 10)
        self.atlas = atlas(self.tau, x)

    def jets(self, s, X):
        r = np.exp(s)
        z = r / (r + self.scale)
        c = multiply(self.B, X.T).T.reshape(len(X), len(self.x), 3, 10)
        g, dg, ddg = shoot.metric(self.frame, self.bg + c[0], 0)
        v, dv, _ = shoot.metric(self.frame, c[1], 1)
        dx = dg[1].copy()
        m = shoot.POW + shoot.W * z
        dg[0] = v + m * g
        dg[1] *= 1 - z
        ddg[0, 0] = (2 * m - 1) * v + (m * (m - 1) + shoot.W * z * (1 - z)) * g
        if len(X) > 2:
            ddg[0, 0] += np.einsum("ik,kab->iab", c[2, :, 0], shoot.E)
        ddg[0, 1] = ddg[1, 0] = (1 - z) * (dv[1] + m * dx)
        ddg[1, 1] *= (1 - z) ** 2
        return g, dg, ddg

    def rhs(self, s, U):
        X = U.reshape(2, -1)
        jets = self.jets(s, X)
        inv = np.linalg.inv(jets[0])
        R = shoot.einstein(inv, [], jets)[0]
        acc = np.einsum("iab,kab->ik", R, shoot.E) / inv[:, 1, 1, None]
        acc[:, 0] *= 2
        acc[:, 4:] *= 2
        return np.concatenate((X[1], multiply(self.Btest, acc.ravel())))

    def run(self, end=1000.0, tol=2e-12):
        self.sol = solve_ivp(
            self.rhs,
            [np.log(self.rho), np.log(end)],
            self.initial.ravel(),
            method="DOP853",
            rtol=tol,
            atol=tol * 1e-3,
            dense_output=True,
        )
        return self.sol.success

    def evaluate(self, r):
        s = np.log(r)
        U = self.sol.sol(s)
        X = np.vstack((U.reshape(2, -1), self.rhs(s, U).reshape(2, -1)[1]))
        g, dg, ddg = self.jets(s, X)
        R = shoot.einstein(np.linalg.inv(g), [], (g, dg, ddg))[0]
        A = self.atlas.copy()
        A[:, 0] *= r / (self.scale + r)
        A[:, 1] /= r * (self.scale + r)
        A[:, 2:] /= self.scale
        G = A.transpose(0, 2, 1) @ g @ A / 4
        return G, R
