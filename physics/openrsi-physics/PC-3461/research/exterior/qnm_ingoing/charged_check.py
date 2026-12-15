"""Off-node checks for exp(-i omega_v v + 2i K psi) in ingoing coordinates.

The physical derivative is taken at fixed corotating angles. Precisely
omega_v = bg.clock * om - 2*K*bg.rotation. Both the physical Einstein
residual and the boundary Ward identity require the psi derivatives.
"""
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent

sys.path.insert(0, str(HERE.parent / 'qnm_alternate'))
try:
    from filter_mode import lin_einstein, stress, observer, magnitude
finally:
    sys.path.pop(0)


def unpack(jets, lam=0, K=0):
    """Expand independent z,mu derivatives in (v,z,mu,psi,phi) order.

    lam = -i omega_v. Ignore any supplied Killing derivatives so the check
    stays independent of the Fourier substitutions in the solver.
    """
    h, d, dd = jets
    h = h.reshape(-1, 5, 5)
    dtype = np.result_type(h, d, dd, lam, 1j if K else 0.)
    p = len(h)
    D = np.zeros((p, 5, 5, 5), dtype=dtype)
    T = np.zeros((p, 5, 5, 5, 5), dtype=dtype)
    n = d.shape[-3]
    if n not in (2, 5):
        raise ValueError('Need two or five coordinate derivative slots')
    base = slice(1, 3) if n == 5 else slice(2)
    D[:, 1:3] = d.reshape(p, n, 5, 5)[:, base]
    T[:, 1:3, 1:3] = dd.reshape(p, n, n, 5, 5)[:, base, base]
    D[:, 0] = lam*h
    if K:
        D[:, 3] = (2j*K)*h
        T[:, 3] = T[:, :, 3] = (2j*K)*D
    T[:, 0] = T[:, :, 0] = lam*D
    return h, D, T


def boundary_report(m, mu):
    """Normalizable response in the original conformal frame at z=1."""
    z = np.ones(1)
    bg = unpack(m.bg.jet(z, mu, compact=True))
    H = unpack(m.jet(z, mu, scaled=True), -1j*m.omega, m.K)
    t, tr, div, lor, g = stress(bg, H)
    Jb = observer(np.linalg.inv(g), True)
    J = observer(np.linalg.inv(bg[0]))
    hnorm = max(np.max(magnitude(J, H[0])), 1.e-200)
    tnorm = np.max(magnitude(Jb, t))
    size = tnorm if tnorm > 1e-13*hnorm else np.nan
    return dict(stress=tnorm/hnorm, bdy_trace=max(abs(tr))/size,
                ward=max(magnitude(Jb, div))/size, bdy_lorenz=max(magnitude(J, lor))/hnorm)


def inspect(m, n=11, nq=19):
    """Use the same shifted Chebyshev and Gauss samples as qnm/sweep.py.

    The positive norm on complex contour points uses the real background
    at Re(z). The differential equations always use the complex z itself.
    'outer' covers all but the first two panels, so its lower bound depends
    on the supplied grid.
    """
    mu = np.polynomial.legendre.leggauss(nq)[0]
    t = np.sin(np.pi*(np.arange(n)+.357)/(2*n))**2
    zs = [np.array([0.])]+[m.grid.segment(i, t) for i in range(len(m.c))]
    z = np.concatenate(zs)
    bg = unpack(m.bg.jet(z, mu, compact=False))
    H = unpack(m.jet(z, mu), -1j*m.omega, m.K)
    J = observer(np.linalg.inv(m.bg.jet(z.real, mu, compact=False)[0].reshape(-1, 5, 5)))
    E, C, tr = lin_einstein(bg, H)

    def profile(x):
        return np.max(x.reshape(len(z), len(mu)), axis=1)

    size = profile(magnitude(J, H[0]))
    result = {}
    for key, data in [('ein', magnitude(J, E)), ('lorenz', magnitude(J, C)), ('trace', abs(tr))]:
        a = profile(data)
        result[key] = np.max(a)/max(size)
        if key == 'ein':
            result['horizon'] = a[0]/size[0]
            result['outer'] = max(a[1+2*n:])/max(size[1+2*n:])
    result.update(boundary_report(m, mu))
    result['tail'] = max(np.max(abs(c[-2:])) for c in m.c)
    return {k: float(v) for k, v in result.items()}


def charged_test():
    """A Fourier multiple of a Killing vector must produce a pure-gauge variation."""
    from gnc import Background
    z = np.array([0., .06-.08j, .31, .63, .87])
    mu = np.array([-.82, -.12, .35, .61])
    bg = Background(0, scale=4.)
    g = bg.jet(z, mu)
    lam = -1j*(2.1-.55j)
    for K in (2, -1):
        wave = np.array([lam, 0, 0, 2j*K, 0])
        # X = exp(lam*v + 2iK*psi) d/dv, so h = d(phase) sym g(v,.).
        def lie(jet):
            one = jet[..., 0, :, None]*wave
            return one+one.swapaxes(-1, -2)
        h = [lie(x) for x in g]
        E = lin_einstein(unpack(g), unpack(h, lam, K))[0]
        err = np.max(abs(E))/np.max(abs(h[0]))
        print('K', K, 'gauge Einstein residual', err)
        assert err < 1e-10
        # The Ward operator receives exactly i m_psi g^{psi a} T_{ab}.
        b = bg.jet(1., mu, compact=True)
        # Use generic data here, independent of the pure-gauge bulk test.
        rng = np.random.default_rng(3461)
        h = [rng.normal(size=x.shape) for x in b]
        h = [x+x.swapaxes(-1, -2) for x in h]
        T, _, div, _, G = stress(unpack(b), unpack(h, lam, K))
        div0 = stress(unpack(b), unpack(h, lam, 0))[2]
        extra = (2j*K)*(np.linalg.inv(G)@T)[:, 2]
        np.testing.assert_allclose(div-div0, extra, rtol=1e-12, atol=1e-12)


def neutral_test():
    """Compare with the biaxial checker on a freshly computed Kerr mode."""
    sys.path.insert(0, str(HERE.parent/'qnm'))
    from sweep import inspect as reference, grid, Background, Multi, seeds
    p = Multi(Background(0, scale=4.), grid(12), (0,))
    frequency, vectors = p.near(seeds['a'][1], k=1)
    m = p.mode(frequency[0], vectors[:, 0])
    m.K = 0
    expected = reference(m)
    measured = inspect(m)
    for key, value in measured.items():
        np.testing.assert_allclose(value, expected[key], rtol=1e-12, atol=1e-14)
    print('K=0', m.om, measured)


def five_panel_test():
    """Check a growing K=8 candidate on the alternative five-panel mesh."""
    sys.path.insert(0, str(HERE.parent/'qnm'))
    from charged import Background, Rotating, grid
    for tau in (.1, -.1):
        roots = []
        for n, angle, fix, degree in [(22, -.85, 0., 28), (20, 0., .5, 20)]:
            bg = Background(tau, degree=degree, scale=4.)
            problem = Rotating(bg, grid(n, angle), 8, range(6, 19, 2), trace_fix=fix)
            o, y = problem.near(17.451+.0016j, k=1)
            m = problem.mode(o[0], y[:, 0])
            del problem
            result = inspect(m, nq=37)
            print(tau, n, angle, fix, degree, m.om, result, flush=True)
            assert abs(m.om-bg.frequency(m.omega, 2*m.K)) < 1e-12
            assert result['ein'] < 1e-5 and result['lorenz'] < 1e-6
            assert result['stress'] > .9 and result['ward'] < 1e-5
            assert m.om.imag > .001
            roots.append(m.om)
        assert abs(roots[0]-roots[1]) < 1e-8


if __name__ == '__main__':
    charged_test()
    neutral_test()
    if '--five-panel' in sys.argv:
        five_panel_test()
