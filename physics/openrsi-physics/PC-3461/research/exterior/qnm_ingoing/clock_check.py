"""Check the clock by direct angular differentiation and integration at z=1."""
import csv

import numpy as np
from scipy.special import eval_legendre, roots_legendre

from gnc import Background, HERE


def endpoint(bg):
    mu, w = roots_legendre(64)
    g, d, _ = bg.jet(1., mu, compact=True)
    g, du = g[0], d[0, :, 2]
    b = g[:, 3, 3]
    U = 2*g[:, 3, 4]/b
    Up = (2*du[:, 3, 4]-U*du[:, 3, 3])/b
    q = g[:, 0, 3]/b
    plane = g[:, 4, 4]-b*U**2/4
    V = (g[:, 0, 4]-g[:, 0, 3]*U/2)/plane
    N = np.sqrt(q**2 + plane*V**2/b-g[:, 0, 0]/b)
    kill = [0, 3, 4]
    cross = g[:, 2, kill]
    gram = g[:, kill, :][:, :, kill]
    mm = g[:, 2, 2]-np.sum(cross*np.linalg.solve(gram, cross[..., None])[..., 0], axis=1)
    E = 4*mm*(1-U**2)/(b*Up**2)
    F = 4*plane/(b*(1-U**2))
    weight = w*Up/2
    assert min(Up) > 0 and min(b) > 0 and min(N) > 0 and min(E) > 0 and min(F) > 0
    assert abs(weight.sum()-1) < 2e-11
    clock, spin = weight @ N, weight @ q
    q4 = 9*weight @ ((q-spin)*eval_legendre(4, U))/clock
    if not bg.tau:
        err = np.array([E-1, F-1, U-mu, N-clock, q-spin, V])
        assert np.max(abs(err)) < 5e-12
        assert abs(bg.frequency(0, 1)-np.sqrt(1+1/2.8)) < 1e-14
    assert max(abs(clock-bg.clock), abs(spin-bg.rotation)) < 2e-8
    return dict(tau=bg.tau, degree=bg.degree, clock=clock, rotation=spin,
                delta_clock=clock-bg.clock, delta_rotation=spin-bg.rotation,
                q4=q4, min_N=min(N)/clock, min_E=min(E), min_F=min(F))


if __name__ == '__main__':
    runs = [(0,), (.1,), (.1, 20), (-.1,), (-.1, 20), (.25,)]
    rows = [endpoint(Background(*args)) for args in runs]
    with (HERE/'clocks.csv').open('w') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    print((HERE/'clocks.csv').read_text())
