"""Extract the conformal source at fixed Hopf latitude from the GNC tangential block."""

import csv
from outward import *
from numpy.polynomial import Legendre


def boundary(m, r):
    G, R = m.evaluate(r)
    b = G[:, 3, 3]
    U = 2 * G[:, 3, 4] / b
    q = G[:, 0, 3] / b
    phi = G[:, 4, 4] - b * U**2 / 4
    V = (G[:, 0, 4] - G[:, 0, 3] * U / 2) / phi
    lapse = np.sqrt(q * q + phi * V * V / b - G[:, 0, 0] / b)
    W = q - U * V / 2
    orb = [0, 3, 4]
    tmp = G[:, orb, :][:, :, orb]
    mm = G[:, 2, 2] - np.sum(
        G[:, 2, orb] * np.linalg.solve(tmp, G[:, orb, 2, None])[:, :, 0], axis=1
    )
    Ufit = Legendre.fit(m.x, U, min(m.n + 26, len(U) - 2), domain=[-1, 1])
    DU = Ufit.deriv()(m.x)
    assert (
        min(DU) > 0 and min(b) > 0 and min(phi) > 0 and min(mm) > 0 and min(lapse) > 0
    )
    weight = m.w * DU / 2
    n0 = weight @ lapse
    q0 = weight @ q
    F = 4 * phi / (b * (1 - U * U))
    E = 4 * mm * (1 - U * U) / (b * DU * DU)
    out = dict(
        mu=m.x,
        U=U,
        dU=DU,
        b=b,
        N=lapse / n0,
        q=(q - q0) / n0,
        V=V / n0,
        W=(W - q0) / n0,
        E=E,
        F=F,
    )
    return out, n0, q0


def write(m, r, name):
    b, n0, q0 = boundary(m, r)
    path = HERE / (name + ".csv")
    with path.open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(b)
        out.writerows(zip(*b.values()))
    print(path.name, n0, q0)
