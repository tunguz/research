"""Centered differences along the actual smooth-horizon branch."""

from tempfile import TemporaryDirectory
from archive import HERE, Archive, build, profile, Path
from outward_checks import moments, save


def test(tau, n, h):
    g = []
    with TemporaryDirectory() as tmp:
        for v in [tau - h, tau + h]:
            x = round(v, 6)
            profile(x, Path(tmp))
            m = Archive(build(x, n, N=42, a=1.25, rho=1.0, eta=0.8, tol=5e-13), nq=54)
            g.append(moments(m, 1e6))
    slopes = {k: (g[1][k] - g[0][k]) / (2 * h) for k in ["q2", "q4", "q6", "q8"]}
    print(tau, n, h, slopes, flush=True)
    assert 0.145 < slopes["q4"] < 0.19
    return dict(tau=tau, n=n, h=h, **slopes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = []
    for tau in [0.1, 0.25]:
        for n, h in [(12, 0.004), (16, 0.002), (16, 0.001)]:
            rows.append(test(tau, n, h))
    save("tangent.csv", rows)
