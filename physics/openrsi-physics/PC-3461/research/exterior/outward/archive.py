"""Assemble a C² exterior from Taylor coefficients and log-radius panels."""

from outward import *
from contour import Continue
import numpy.polynomial.chebyshev as cheb
from extract import boundary, write
from shoot_wall import quotient
from shoot_check import circularity
import gram


def hermite(acc, x0, x1, d):
    """Fit acceleration, integrate twice, correct moments to match both end jets."""
    k = len(acc) - 1
    nodes = np.cos(np.pi * np.arange(k + 1) / k)
    a = np.linalg.solve(cheb.chebvander(nodes, k), acc)

    def integ(u, v):
        y = cheb.chebint(u, axis=0, scl=d)
        y[0] += v - cheb.chebval(-1, y)
        return y

    v = integ(a, x0[1])
    y = integ(v, x0[0])
    vdiff = x1[1] - cheb.chebval(1, v)
    ydiff = x1[0] - cheb.chebval(1, y)
    c = 3 * vdiff / (4 * d)
    h = 15 * (vdiff - ydiff / d) / (4 * d)
    a[0] += c / 2
    a[2] -= c / 2
    a[1] += h / 4
    a[3] -= h / 4
    return integ(integ(a, x0[1]), x0[0])


def inner(terms, scale, rho):
    z = rho / (rho + scale)
    k = np.arange(1, len(terms) + 1)
    b = k * (1 - z)
    return multiply(np.stack((z**k, b * z**k, (b * b - b * z) * z**k)), terms)


def build(
    tau, n, N=60, a=1.6, rho=2.0, eta=0.85, end=1e6, panels=12, degree=20, tol=2e-13
):
    m = Continue(tau, n, N, scale=a, rho=rho, eta=eta)
    if not m.run(end, tol):
        raise ArithmeticError("The continuation failed")
    s = np.linspace(np.log(rho), np.log(end), panels + 1)
    x = np.cos(np.pi * np.arange(degree + 1) / degree)
    p = []
    terms = np.asarray(m.obj.terms)
    X0 = inner(terms, a, rho)
    for l, h in zip(s[:-1], s[1:]):
        d = (h - l) / 2
        V = np.array([m.sol.sol(v) for v in l + d * (1 + x)])
        A = np.array(
            [m.rhs(v, u).reshape(2, -1)[1] for v, u in zip(l + d * (1 + x), V)]
        )
        A[-1] = X0[2]
        X1 = np.vstack((V[0].reshape(2, -1), A[0]))
        p.append(hermite(A, X0, X1, d))
        X0 = X1
    return dict(tau=tau, n=n, scale=a, s=s, terms=terms, p=np.array(p))


class Archive(March):
    """Read-only metric representation. Evaluation needs no radial evolution."""

    def __init__(self, data, nq=60):
        if isinstance(data, (str, Path)):
            data = np.load(data, allow_pickle=False)
        self.tau, self.n, self.scale = (
            float(data["tau"]),
            int(data["n"]),
            float(data["scale"]),
        )
        self.s, self.terms, self.p = data["s"], data["terms"], data["p"]
        self.profile = profile(self.tau)
        self.initial = self.terms[:2]
        self.setgrid(nq)

    def panel(self, i, t):
        a = self.p[i]
        x = 2 * (t - self.s[i]) / (self.s[i + 1] - self.s[i]) - 1
        q = [a]
        for _ in range(2):
            q.append(cheb.chebder(q[-1], scl=2 / (self.s[i + 1] - self.s[i]), axis=0))
        return np.stack([cheb.chebval(x, p) for p in q])

    def state(self, r):
        s = np.log(r)
        if s < self.s[0]:
            return inner(self.terms, self.scale, r)
        if s > self.s[-1] + 1e-10:
            raise ValueError("outside radial grid")
        return self.panel(max(0, np.searchsorted(self.s, s) - 1), s)

    def seams(self):
        x = inner(self.terms, self.scale, np.exp(self.s[0]))
        out = []
        for i in range(len(self.s) - 1):
            out.append(abs(self.panel(i, self.s[i]) - x).max(axis=1))
            x = self.panel(i, self.s[i + 1])
        return np.max(out, axis=0)

    def evaluate(self, r):
        g, dg, ddg = self.jets(np.log(r), self.state(r))
        R = shoot.einstein(np.linalg.inv(g), [], (g, dg, ddg))[0]
        A = self.atlas.copy()
        A[:, 0] *= r / (self.scale + r)
        A[:, 1] /= r * (self.scale + r)
        A[:, 2:] /= self.scale
        G = A.transpose(0, 2, 1) @ g @ A / 4
        return G, R

    def metric(self, r):
        g, dg, ddg = self.jets(np.log(r), self.state(r))
        A = self.atlas.copy()
        A[:, 0] *= r
        A[:, 1] /= r
        A[:, 2:] *= (r + self.scale) / self.scale
        trans = lambda z: A.transpose(0, 2, 1) @ z @ A / 4
        f = np.stack(
            [np.full(len(A), 1 / r), (r + self.scale) / self.scale / self.frame[0]]
        )
        return (
            trans(g),
            np.moveaxis(trans(dg) * f[..., None, None], 0, 1),
            np.moveaxis(trans(ddg) * (f[None] * f[:, None])[..., None, None], 2, 0),
        )

    def check(self, r):
        z = self.metric(r)
        G, h = quotient(*z)
        A, B = gram.normalized(G[0], h[0], *gram.einstein(*G, *h))
        res = max(np.max(abs(A)), np.max(abs(B)))
        cur = circularity(z, G, h)
        spin = self.w @ gram.spin_density(G[0], G[1], h[0])
        drift = np.max(abs(spin / (2 * self.profile["j_left"]) - [1, 0]))
        return res, cur, drift


if __name__ == "__main__":
    for tau, n in [(0.1, 20), (0.25, 16), (0.1, 28)]:
        data = build(tau, n)
        m = Archive(data)
        print("seams", m.seams(), flush=True)
        for r in [0.01, 0.2, 1, 2, 3, 6, 10, 15, 32, 64, 128, 512, 1e3, 1e4, 1e5, 1e6]:
            G, R = m.evaluate(r)
            print(
                "rho %.4g weighted %.3e Gram %.3e curl %.3e spin %.3e"
                % (r, np.max(abs(R)), *m.check(r)),
                flush=True,
            )
        np.savez_compressed(HERE / f"solution_{tau}_{n}.npz", **data)
        write(m, 1e6, "boundary_" + str(tau) + "_" + str(n))
