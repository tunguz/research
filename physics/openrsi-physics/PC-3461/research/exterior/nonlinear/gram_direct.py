"""Independent full five-dimensional Christoffel check for gram.py."""
import numpy as np
from gram import einstein, normalized, spin_density


def _data(G, dG, d2G, h, dh, d2h):
    """Construct the full 5x5 metric and its connection from one jet.

    The derivative indices range over all five coordinates. Killing
    directions are numbered 0,1,2 and have zero partial derivatives.
    """
    g = np.zeros((5, 5))
    dg = np.zeros((5, 5, 5))
    d2g = np.zeros((5, 5, 5, 5))
    g[:3, :3], g[3:, 3:] = G, h
    dg[3:, :3, :3], dg[3:, 3:, 3:] = dG, dh
    d2g[3:, 3:, :3, :3], d2g[3:, 3:, 3:, 3:] = d2G, d2h
    inv = np.linalg.inv(g)
    def lower(q):
        return np.array([[[(q[i,a,j]+q[j,a,i]-q[a,i,j])/2 for j in range(5)]
                           for i in range(5)] for a in range(5)])
    lo = lower(dg)
    ga = np.einsum('ia,ajk->ijk', inv, lo)
    dg_inv = -inv @ dg @ inv
    dga = (np.einsum('xia,ajk->xijk', dg_inv, lo)
           + np.einsum('ia,xajk->xijk', inv, np.array([lower(q) for q in d2g])))
    return g, dg, inv, dg_inv, ga, dga


def direct(G, dG, d2G, h, dh, d2h):
    """Compute the full five-dimensional Einstein residual at one point."""
    g, _, _, _, ga, dga = _data(G, dG, d2G, h, dh, d2h)
    return (4*g + np.einsum('aaij->ij', dga) - np.einsum('jaia->ij', dga)
            + np.einsum('aab,bij->ij', ga, ga) - np.einsum('ajb,bia->ij', ga, ga))


def gauged(args, reference):
    """Physical Einstein residual minus half Lie derivative along DeTurck vector."""
    g, dg, inv, dinv, ga, dga = _data(*args)
    _, _, _, _, ref, dref = _data(*reference)
    xi = np.einsum('ij,aij->a', inv, ga-ref)
    dxi = (np.einsum('pij,aij->pa', dinv, ga-ref)
           + np.einsum('ij,paij->pa', inv, dga-dref))
    S = dxi @ g
    lie = np.einsum('a,aij->ij', xi, dg) + S + S.T
    return direct(*args) - .5*lie, xi


def gauge_checks():
    """Compare independent all-component Einstein-DeTurck values and vectors."""
    import deturck as dt
    rng = np.random.default_rng(833)
    for tau in (0, -6, 4):
        z = np.linspace(.02, .98, 18)
        mu = rng.uniform(-.9, .9, z.shape)
        s = dt.size(tau)
        reference = np.zeros((len(z), 6, 9))
        reference[:,0,:] = dt.inner(tau, mu, s)*(1-z[:, None])
        trial = reference + rng.normal(0, .1, reference.shape)
        G, h, _ = dt.metric(s, z, mu, trial)
        alljets = list(zip(*G, *h))
        for ref in (trial, reference):
            GB, hb, _ = dt.metric(s, z, mu, ref)
            other = zip(*GB, *hb)
            rows = [gauged(*pair) for pair in zip(alljets, other)]
            tensor, vec = map(np.asarray, zip(*rows))
            r = dt.reference(s, z, mu, ref)
            _, xi, eh, eg = dt.residual(s, z, mu, trial, r, diagnostics=True)
            err = max(abs(eh-tensor[:, 3:, 3:]).max(),
                      abs(eg-tensor[:, :3, :3]).max(),
                      abs(tensor[:, :3, 3:]).max(), abs(tensor[:, 3:, :3]).max(),
                      abs(vec[:, 3:]-xi).max(), abs(vec[:, :3]).max())
            assert err < 1.e-8, err
            if ref is trial:
                assert abs(xi).max() < 1.e-10
            else:
                assert abs(xi).max() > .1
            print('PASS  5D DeTurck tau', tau, 'off reference', ref is reference,
                  'max coordinate discrepancy', '%.3g'%err)


def charges():
    """Komar current on two cuts of each horizon and at equal-spin Kerr."""
    mu, w = np.polynomial.legendre.leggauss(24)
    s = 7/5
    J = 2*np.sqrt(2*s**3*(1+2*s))*(1+s)
    for tau, expected in ((0, J), (-6, 20.7154226), (4, 22.1768217)):
        for z in (-.4, .24):
            rows = [sample(tau, z, x, 0, n=24, radius=.0015) for x in mu]
            G,dG,_,h,_,_ = map(np.asarray, zip(*rows))
            j, k = w @ spin_density(G,dG,h)
            assert abs(j-expected) < 1.e-7 and abs(k) < 1.e-9, (j,k)
        print('PASS  two throat cuts, tau',tau,'Komar charges', '%.9f'%j, '%.2g'%k)


def throat(tau, z, mu, drift):
    """Finite-amplitude horizon metric and a deliberately off-shell variation."""
    from axes import horizon
    H = horizon(tau, mu)
    x = np.ones_like(z+mu)
    R = np.exp(z)
    a, b, k, C = (H[key] for key in ('Gamma', 'b', 'k', 'C'))
    f = H['F']*(1-mu**2)
    w = np.stack([x*k*R, x, x*C], axis=-1)
    G = b[..., None, None]*w[..., :, None]*w[..., None, :]
    G[..., 0, 0] -= a*R**2
    G[..., 2, 2] += f
    h = np.zeros(G.shape[:-2]+(2, 2), dtype=G.dtype)
    h[..., 0, 0] = a
    h[..., 1, 1] = H['E']/(1-mu**2)
    # Exercise nonseparability and a nondiagonal, curved base metric.
    G[..., 0, 1] += drift*a*R**2*mu
    G[..., 1, 0] = G[..., 0, 1]
    G[..., 1, 2] += drift*(1-mu**2)*R
    G[..., 2, 1] = G[..., 1, 2]
    h[..., 0, 1] = h[..., 1, 0] = drift*R*(1+mu)
    h[..., 0, 0] += drift*R*mu**2
    h[..., 1, 1] += drift*R**2
    return G, h


def sample(tau, z, mu, drift, n=24, radius=.035):
    """Differentiate both metric blocks by Cauchy quadrature on two circles."""
    circle = radius*np.exp(2j*np.pi*np.arange(n)/n)
    r, s = circle[:, None], circle[None, :]
    def jets(g):
        def d(i, j):
            w = (2 if i==2 or j==2 else 1)/(r**i*s**j)
            return np.mean(w[..., None, None]*g, axis=(0, 1)).real
        second = np.array([[d(2, 0), d(1, 1)], [d(1, 1), d(0, 2)]])
        return d(0, 0), np.array([d(1, 0), d(0, 1)]), second
    g, h = throat(tau, z+r, mu+s, drift)
    return (*jets(g), *jets(h))


def checks():
    for tau in (-6, 4):
        for drift in (0, .027):
            rows = [sample(tau, z, mu, drift)
                    for z in (-.67, .38) for mu in (-.78, -.16, .28, .71)]
            args = tuple(np.array(t) for t in zip(*rows))
            G, h = args[0], args[3]
            fiber, base = einstein(*args)
            total = np.stack([direct(*row) for row in rows])
            diff = max(abs(total[..., :3, :3]-fiber).max(),
                       abs(total[..., 3:, 3:]-base).max(),
                       abs(total[..., :3, 3:]).max(), abs(total[..., 3:, :3]).max())
            norm = max(abs(x).max() for x in normalized(G, h, fiber, base))
            assert diff < 2.e-10, diff
            if drift == 0:
                assert norm < 5.e-8, norm
            else:
                assert norm > .1, norm
            print('PASS  tau', tau, 'drift', drift, 'max orthonormal residual',
                  '%.3g'%norm, 'max coordinate discrepancy', '%.3g'%diff)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Leave Python assertions enabled.')
    checks()
    charges()
    gauge_checks()
