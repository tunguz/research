"""Local, continuum angular obstruction with exact polynomial centres.

Use python3 -B tube.py for the proof checks, NumPy and python-flint required.
With --fit also run the separate floating point solves and comparisons.
"""

from pathlib import Path
import argparse
import csv
import numpy as np
import json
import sys

HERE = Path(__file__).resolve().parent
SCALE = 10**10
ORDER = 28
FIELDS = "ARcU"


def fit():
    from numpy.polynomial import chebyshev as ch
    from scipy.integrate import quad

    sys.path.insert(0, str(HERE.parent))
    from hunt import DEPTH, load
    from experiment import refine
    from balanced import Balanced
    from match import cut
    from axes import _background

    def wall(tau, p, state, mu, outer):
        """Return inverse radial lapse, radial log volume derivative,
        regular meridional shift, angular log volume derivative."""
        if outer:
            G, h = p.outside(state[0], p.z[:1], mu)
            k = cut(G, h, mu * 0, mu * 0)
            H, dH = h[:2]
            g, dg = G[:2]
        else:
            G, h, r1, r2 = p.inside(mu)
            k = cut(G, h, r1, r2)
            s = p.s
            d = s * s * (1 + 2 * s)
            x = s / (1 - p.z[0])
            C = 2 * np.sqrt(2 * s * (1 + s)) * (2 / s - 1 / (1 + s))
            rho0 = C * quad(lambda t: 0.5 / np.sqrt(t + d / t), s, x, epsabs=1.0e-15)[0]
            rho = rho0 * (1 + 3 * s) / s * _background(tau)[0](mu)
            # Change to w=log(rho / rho_cut(mu)), with angles unchanged.
            T = np.zeros((len(mu), 2, 2))
            T[:, 0, 0] = rho
            T[:, 0, 1] = r1
            T[:, 1, 1] = 1.0
            dT = np.zeros((len(mu), 2, 2, 2))
            dT[:, 0, 0, 0] = rho
            dT[:, 0, 0, 1] = dT[:, 1, 0, 0] = r1
            dT[:, 1, 0, 1] = r2
            H = T.swapaxes(-1, -2) @ h[0] @ T
            dH = T[:, None].swapaxes(-1, -2) @ np.einsum("nki,nkjl->nijl", T, h[1]) @ T[:, None]
            D = dT.swapaxes(-1, -2) @ h[0][:, None] @ T[:, None]
            dH += D + D.swapaxes(-1, -2)
            g, dg = G[0], np.einsum("nki,nkjl->nijl", T, G[1])
        A = np.sqrt(np.linalg.inv(H)[:, 0, 0])
        R, U = 0.5 * (
            np.einsum("nij,nkji->kn", np.linalg.inv(g), dg) + dH[:, :, 1, 1].T / H[:, 1, 1]
        )
        sigma = H[:, 0, 1] / H[:, 1, 1]
        c = sigma / (1 - mu**2)
        ds = (dH[:, 1, 0, 1] - sigma * dH[:, 1, 1, 1]) / H[:, 1, 1]
        tr = np.einsum("nij,nji->n", np.linalg.inv(k[0]), k[2]) + k[3]
        assert np.max(np.abs(tr - A * (R - ds - sigma * U))) < 1.0e-7
        return np.stack((A, R, c, U)), ds, tr

    def compare(p, state, outer, coefs):
        x, w = np.polynomial.legendre.leggauss(80)
        d, ds, tr = wall(p.tau, p, state, x, outer)
        y = ch.chebval(x, coefs)
        s = ch.chebval(x, ch.chebder(coefs[:, 2]))
        e = np.max(abs(y - d), axis=1)
        z = np.max(abs(ds - (1 - x * x) * s + 2 * x * y[2]))
        t = y[0] * (y[1] + 2 * x * y[2] - (1 - x * x) * (s + y[2] * y[3]))
        j = np.max(abs(t - tr))
        moment = 4.5 * np.dot(w * tr, (35 * x**4 - 30 * x**2 + 3) / 8)
        return dict(**dict(zip(FIELDS, e)), ds=z, trace=j, degree4=moment)

    ref = {}
    arrays = {}
    rows = []
    for tau, dep in DEPTH.items():
        for root, data in enumerate(load(tau)):
            p = Balanced(tau, 22, 6, dep)
            states = [(p, data)]
            for n, m in ((32, 8), (44, 10)):
                p, data = refine(p, data, n, m, power=3)
                states.append((p, data))
            prefix = "n" if tau < 0 else "p"
            arrays[prefix + str(root)] = data[0][:, :, :6]
            arrays[prefix + "s"] = np.array(p.s)
            for outer in range(2):
                if root and not outer:
                    continue
                label = str(tau) + ("/" + str(root) if outer else "/inside")
                x = ch.chebpts1(48)
                fields = wall(tau, p, data, x, outer)[0]
                coeff = ch.chebfit(x, fields.T, ORDER)
                z = np.rint(SCALE * coeff).astype(np.int64)
                ref[label] = z.T.tolist()
                for q, d in states:
                    result = compare(q, d, outer, z / SCALE)
                    rows.append(dict(tau=tau, root=root if outer else "inside", n=q.n, **result))
                print(label, p.n, rows[-1], flush=True)
    np.savez_compressed(HERE / "tube.npz", **arrays)
    (HERE / "tube.json").write_text(json.dumps(ref, sort_keys=True, indent=1) + "\n")
    with (HERE / "tube.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def verify():
    from itertools import product
    from flint import arb, arb_poly as poly, ctx

    sys.path.insert(0, str(HERE.parents[3] / "spectrum"))
    from audit_existence import norm, profile, certify

    raw = json.loads((HERE / "tube.json").read_text())
    ctx.prec = 512
    x = poly([0, 1])
    q = 1 - x * x
    p = (35 * x**4 - 30 * x**2 + 3) * arb("0.125")
    w = q * p.derivative()

    def mean(poly):
        return sum((poly[k] / (k + 1) for k in range(0, poly.length(), 2)), arb(0))

    def rms(poly):
        return mean(poly * poly).sqrt()

    def centres(tau, key):
        def build(seq):
            assert len(seq) == ORDER + 1 and all(type(i) is int for i in seq)
            a, b = poly([1]), x
            result = poly([])
            for coeff in seq:
                result += a * coeff
                a, b = b, 2 * x * b - a
            return result * (arb(1) / SCALE)

        data = raw[str(tau) + "/" + str(key)]
        assert data[0][0] > sum(abs(v) for v in data[0][1:])
        return [build(c) for c in data], sum(abs(v) for v in data[0]) * arb(1) / SCALE

    def grid(tau, key, arrays):
        """Whole-interval inclusion of the exact interpolant of saved dyadic fields."""
        n, m = 44, 10
        name = "n" if tau < 0 else "p"
        vals = arrays[name + str(key)]
        assert vals.shape == (n + 1, m, 6)

        def exact(z):
            u, v = float(z).as_integer_ratio()
            return arb(u) / v

        s = exact(arrays[name + "s"])
        depth = arb(36) / 5 if tau < 0 else arb(27) / 4
        z = (-depth).exp()
        Y = s * z / (1 - z)
        X = s + Y
        a0 = X / (4 * (Y + 1 + 3 * s))
        ratio = 1 / (Y + 1 + 3 * s)
        # Radial endpoint spectral derivative in u=log(x-s).
        dz = [0] + [
            arb(1 if i == n else 2) * (-1) ** (i + 1) / (1 - (arb.pi() * i / n).cos())
            for i in range(1, n + 1)
        ]
        dz[0] = -sum(dz[1:])
        dz = [v * (2 * (1 - z) / depth) for v in dz]
        # Gauss-Chebyshev angle nodes extended to both hemispheres by parity.
        ts = [poly([1]), x]
        while len(ts) < 2 * m:
            ts.append(2 * x * ts[-1] - ts[-2])
        us = [(arb.pi() * (2 * i + 1) / (4 * m)).sin() for i in range(m)]

        def interp(k, radial=False):
            y = [
                (
                    sum(dz[i] * exact(vals[i, j, k]) for i in range(n + 1))
                    if radial
                    else exact(vals[0, j, k])
                )
                for j in range(m)
            ]
            h = poly([])
            for i in range(int(k == 2), 2 * m, 2):
                beta = sum(ts[i](u) * v for u, v in zip(us, y)) * (2 if i else 1) / m
                h += ts[i] * beta
            return h

        a, j, d, f, b, ell = (interp(k) for k in range(6))
        r = 1 + Y / (2 * X) + Y * ratio / 2
        r = poly([r]) + (
            interp(3, True) + interp(4, True) + 2 * interp(1, True) + q * interp(5, True)
        ) * arb(".5")
        u = (f + b + 2 * j + q * ell).derivative() * arb(".5")
        (a_ref, r_ref, c_ref, u_ref), _ = centres(tau, key)
        errors = [arb(0)] * 5
        # Even/odd parity reduces [-1,1] to [0,1].
        cells = 512
        raw = [
            a,
            j,
            d,
            a.derivative(),
            j.derivative(),
            d.derivative(),
            r - r_ref,
            u - u_ref,
            a_ref.derivative(),
            c_ref.derivative(),
        ]

        def center(f):
            return 1 / (a0 * (a(f).exp() - ratio * q(f) * d(f) ** 2 * (-j(f)).exp())).sqrt()

        for i in range(cells):
            t = arb(2 * i + 1) / (2 * cells)
            h = arb(1) / (2 * cells)
            T = poly([t, h])

            def enclose(g):
                z = g(T)
                return z[0] + arb(0, norm(z - z[0], 1))

            a1, j1, d1, ap, jp, dp, dr, du, ap0, cp0 = map(enclose, raw)
            v = t + arb(0, h)
            w = 1 - v * v
            e = (-j1).exp() * ratio
            l = a1.exp() - e * w * d1 * d1
            assert l > 0
            lp = a1.exp() * ap - e * (2 * w * d1 * dp - (2 * v + w * jp) * d1 * d1)
            da = -lp / (2 * l * (a0 * l).sqrt()) - ap0
            dc = e * (dp - jp * d1) - cp0
            values = (
                abs(center(t) - a_ref(t)) + h * abs(da),
                abs(dr),
                abs(ratio * d(t) * (-j(t)).exp() - c_ref(t)) + h * abs(dc),
                abs(du),
                abs(w * p(v) * da),
            )
            errors = [max(prev, curr.upper()) for prev, curr in zip(errors, values)]
        limits = map(arb, ("8e-5", "3e-10", "1.3e-6", "2e-10", ".0035"))
        print("44 x 10", tau, key, "uniform errors", *[e.str(4) for e in errors])
        assert all(e < bound for e, bound in zip(errors, limits))

    def check_centres(tau, outer):
        # A, R, c and U are allowed to be chosen independently from their
        # respective convex hulls. All maxima follow by separate convexity.
        signed = 1 if tau == -6 else -1
        if outer:
            if tau == -6:
                M, B, C, D, J, L = map(arb, ("7", ".67", ".017", ".11", ".16", ".646"))
            else:
                M, B, C, D, J, L = map(arb, ("5.1", ".9", ".019", ".06", ".082", ".394"))
            da, dr, dc, du, dp = map(arb, (".01", ".003", ".0015", ".01", ".05"))
            keys = [0, 1, 2]
        else:
            M, B, C, D, J = map(arb, ("4", "1.001", ".00002", ".11", ".056"))
            L = arb(".12" if tau == -6 else ".07")
            da, dr, dc, du, dp = map(arb, (".003", ".001", ".00025", ".01", ".05"))
            keys = ["inside"]
        points = [centres(tau, k) for k in keys]
        for (a, r, c, u), anorm in points:
            assert anorm < M and rms(r) < B and rms(c) < C and rms(u) < D
        vertices = list(zip(*(d for d, n in points)))
        lo = []
        for a, r, c, u in product(*vertices):
            linear = signed * 9 * mean(a * (p * r + w * c))
            assert rms(q * p * (a.derivative() - a * u)) < J
            if outer:
                assert linear > L, linear
            else:
                assert linear < L, linear
            lo.append(linear)
        E = (
            3 * (da * B + (M + da) * dr)
            + 10 * (da * C + (M + da) * dc)
            + 9 * (C + dc) * (J + dp + da * D + (M + da) * du)
        )
        print(
            "outer" if outer else "inner",
            len(lo),
            "vertex tests, min/max signed low moments",
            min(z.lower() for z in lo).str(9),
            max(z.upper() for z in lo).str(9),
            "error bound",
            E.str(9),
        )
        return L - E if outer else L + E

    def horizon(tau):
        # Replicate the existing contraction proof. It encloses the true
        # horizon G within 1e-9 of the polynomial on [-1,1].
        certify(tau)
        ctx.prec = 512
        data, _ = profile(tau)
        g = poly(data[0])
        r = 1 - g * (1 / g[0])
        m = norm(r, 1)
        assert m < arb(".51")
        # Check that the limiting fields are strictly in the inner tube.
        (a, R, c, U), amax = centres(tau, "inside")

        def sup(f):
            cells = 64
            return max(
                norm(f(poly([arb(j) / cells, arb(1) / cells])), 1).upper()
                for j in range(1 - cells, cells, 2)
            )

        eps = arb("1e-9")
        assert g[0] * (1 - m) - eps > arb(".12")
        # A_*=2/sqrt(G), U_*=G'/(2G) in the adapted horizon coordinates.
        low = arb(".12")
        da = (sup(g * a * a - 4) + eps * amax**2) / (low.sqrt() * (2 + 3 * low.sqrt()))
        du = (sup(g * (2 * U) - g.derivative()) + eps * (1 + 2 * sup(U))) / (2 * low)
        dp = sup(a.derivative() + a * U) + da * sup(U) + (amax + da) * du
        assert sup(a - 4) < 1
        assert da < arb(".003") and du < arb(".01") and dp < arb(".05")
        assert sup(R - 1) < arb(".001") and sup(c) < arb(".00025")
        print("limiting field errors below", *[f.str(6) for f in (da, du, dp)])
        # (1-r)^(-1/2), coefficients positive and <=1.
        N = 40
        coeff = arb(1)
        total, term = poly([1]), poly([1])
        for k in range(1, N + 1):
            term *= r
            coeff *= arb(2 * k - 1) / (2 * k)
            total += term * coeff
        h4 = 9 * mean(p * total) * 2 / g[0].sqrt()
        tail = m ** (N + 1) / (1 - m) * 2 / g[0].sqrt()
        err = tail + arb("1e-9") / arb(".12") ** arb("1.5")
        h4 += arb(0, 3 * err)
        # w >= 0 has mean 1 for both test weights. Thus the uniform
        # pointwise series and warp error also bounds this weighted mean.
        lam = arb(-1) if tau < 0 else arb(7) / 3
        weighted = mean((1 + lam * p) * total) * 2 / g[0].sqrt() + arb(0, err)
        if tau < 0:
            assert arb(".119270") < h4 < arb(".119272")
            assert arb("3.848039") < weighted < arb("3.848041")
        else:
            assert arb("-.069971") < h4 < arb("-.069969")
            assert arb("3.833933") < weighted < arb("3.833935")
        print("certified horizon H4", h4.str(12))
        print("certified horizon weighted mean", weighted.str(12))
        return h4

    for tau in (-6, 4):
        h = horizon(tau)
        ctx.prec = 512
        assert 9 * rms(w) < 10
        a = check_centres(tau, True)
        b = check_centres(tau, False)
        with np.load(HERE / "tube.npz", allow_pickle=False) as arrays:
            for key in range(3):
                grid(tau, key, arrays)
        signed = h if tau == -6 else -h
        bound = arb(".2577" if tau == -6 else ".1071")
        assert signed < b and a - b > bound and b < arb(".152" if tau == -6 else ".102")
        print("PASS  tau", tau, "signed degree-4 gap above", bound.str(4), "margin", (a - b).str(8))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fit",
        action="store_true",
        help="rerun numerical fits and replace tube.npz, tube.json, tube.csv",
    )
    if parser.parse_args().fit:
        fit()
    verify()
