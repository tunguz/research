"""Off-grid tests for archived candidate exteriors. All diagnostics are numerical."""

from archive import Archive, HERE, build, np
from extract import boundary
from scipy.special import eval_legendre
from numpy.polynomial import Legendre
import csv


def rows(m):
    def details(r):
        Q = m.check(r)
        G, R = m.evaluate(r)
        b = G[:, 3, 3]
        A = G[:, 3:, 3:]
        lapse = (
            np.sum(G[:, 0, 3:] * np.linalg.solve(A, G[:, 3:, 0, None])[:, :, 0], axis=1)
            - G[:, 0, 0]
        )
        assert np.min(b) > 0 and np.min(np.linalg.det(A)) > 0 and np.min(lapse) > 0
        assert np.min(np.linalg.eigvalsh(G[:, 2:, 2:])) > 0
        g = m.jets(np.log(r), m.state(r))[0]
        D = np.linalg.inv(g)[:, 1, 1]
        assert np.min(D) > 0
        yield dict(
            tau=m.tau,
            n=m.n,
            rho=r,
            full=np.max(abs(R)),
            gram=Q[0],
            curl=Q[1],
            spin_drift=Q[2],
            normal=np.max(abs(D - 0.25)),
        )

    for r in np.r_[
        np.geomspace(0.01, 1.99, 22),
        np.geomspace(2, 1e6, 142),
        m.s * 0 + np.exp(m.s),
        128,
        1000,
        1e4,
    ]:
        yield from details(r)


def moments(m, r):
    data, n0, q0 = boundary(m, r)
    w = m.w * data["dU"] / 2
    u = data["U"]
    assert abs(np.sum(w) - 1) < 1e-11
    coeff = np.array(
        [
            (2 * j + 1) * (w * data["q"]) @ eval_legendre(j, u)
            for j in (2, 4, 6, 8, 10, 12)
        ]
    )
    return dict(
        tau=m.tau,
        n=m.n,
        rho=r,
        meanN=n0,
        meanQ=q0,
        minUprime=min(data["dU"]),
        minN=min(data["N"]),
        minE=min(data["E"]),
        minF=min(data["F"]),
        **{f"q{2*j+2}": a for j, a in enumerate(coeff)},
    )


def compare(m1, m2, r1, r2):
    x = np.linspace(-1, 1, 199)

    def values(m, r):
        B, _, _ = boundary(m, r)

        def field(key):
            return Legendre.fit(
                B["U"], B[key], min(len(B["U"]) - 5, 48), domain=[-1, 1]
            )(x)

        return np.array([field(k) for k in ("N", "q", "V", "E", "F")])

    return np.max(abs(values(m1, r1) - values(m2, r2)), axis=1)


def save(name, data):
    with (HERE / name).open("w") as handle:
        w = csv.DictWriter(handle, list(data[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(data)


def main(extra):
    report = []
    out = []
    all_data = {}
    for tau, n in [(0.1, 20), (0.1, 28), (0.25, 16)]:
        path = HERE / f"solution_{tau}_{n}.npz"
        m = Archive(path, nq=54)
        all_data[tau, n] = m
        tests = list(rows(m))
        peaks = [max(row[k] for row in tests) for k in ("full", "gram", "curl")]
        spin = max(row["spin_drift"] for row in tests if row["rho"] <= 128)
        assert max(peaks) < (1.0e-8 if tau < 0.2 else 2.0e-6)
        assert spin < 1e-7 and max(m.seams()) < 1e-12
        report.extend(tests)
        for r in [1000, 1e4, 1e5, 1e6]:
            out.append(moments(m, r))
        print(
            tau,
            n,
            "full / Gram / curl",
            peaks,
            "spin through r=128",
            spin,
            "seam",
            max(m.seams()),
        )
        print("1e5 vs 1e6", compare(m, m, 1.0e5, 1.0e6))
        print("q", list(out[-1].values())[-6:])
    print(
        "tau=.1, degree 20 vs 28",
        compare(all_data[0.1, 20], all_data[0.1, 28], 1e6, 1e6),
    )
    if extra:
        for tau, n, other in [(0.1, 16, 28), (0.25, 12, 16), (0.25, 20, 16)]:
            m = Archive(build(tau, n, N=42, a=1.25, rho=1.0, eta=0.8, tol=5e-13), nq=54)
            out.append(moments(m, 1e6))
            print(
                tau,
                n,
                "q",
                list(out[-1].values())[-6:],
                "shape change",
                compare(m, all_data[tau, other], 1e6, 1e6),
            )
        save("moments.csv", out)
    save("radial.csv", report)


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise RuntimeError("Enable assertions")
    main("--refine" in sys.argv)
