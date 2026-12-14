"""Torus-invariant Durkee--Reall O^(2), arXiv:1012.4805 (2.20).

Use from the spectrum directory. Example:
    from backgrounds import load
    from weyl import spectrum
    print(spectrum(load('n0_1'))[:5])
See weyl.md for frame conventions, weak form and limitations.
"""
import numpy as np
from scipy.special import eval_jacobi, roots_legendre


def channels(degree):
    """Return triples (j, spin, unit tensor) for 0 <= j <= degree."""
    eye = np.eye(3)
    def mixed(a, b):
        c = np.outer(eye[a], eye[b])
        return (c+c.T)/np.sqrt(2.)
    components = [(0, np.diag([-1., 2., -1.])/np.sqrt(6.)),
                  (1, mixed(0, 1)), (1, mixed(1, 2)),
                  (2, np.diag([1., 0., -1.])/np.sqrt(2.)), (2, mixed(0, 2))]
    return [(j, s, b) for j in range(degree+1) for s, b in components if j >= s]


def trial(x, degree):
    """Columns of U=GY in the smooth spin basis, together with x derivatives."""
    j, s, e = map(np.asarray, zip(*channels(degree)))
    x = x[:, None]
    d = 1.-x*x
    # Normalized (1-x^2)^(s/2) * d^s P_j / dx^s, s=0,1,2.
    c = np.sqrt((j+.5) * (d/4.)**s
                * np.where(s >= 1, (j+1.)/np.maximum(1, j), 1.)
                * np.where(s >= 2, (j+2.)/np.maximum(1, j-1), 1.))
    p = eval_jacobi(j-s, s, s, x)
    dp = np.where(j == s, 0., (j+s+1.)/2.) * eval_jacobi(
        np.maximum(0, j-s-1), s+1, s+1, x)
    return (c*p)[..., None, None]*e, (c*(dp-s*x/d*p))[..., None, None]*e


def geometry(bg, x):
    """Frame connection, intrinsic curvature and k-dependent coefficients."""
    gs, ps, bs = (bg[k] for k in ('G', 'P', 'B'))
    g, p, b = gs(x), ps(x), bs(x)
    if min(g.min(), p.min(), b.min(), bg['K']) <= 0:
        raise ValueError("Expected a regular rotating profile with positive G,P,B,K")
    gp, pp, bp = gs.deriv()(x), ps.deriv()(x), bs.deriv()(x)
    gpp, ppp, bpp = gs.deriv(2)(x), ps.deriv(2)(x), bs.deriv(2)(x)
    a = (1-x*x)*b/g
    ap = ((1-x*x)*bp-2*x*b-a*gp)/g
    app = ((1-x*x)*bpp-4*x*bp-2*b-2*ap*gp-a*gpp)/g
    r, t = np.sqrt(a), np.sqrt(p)
    u = .5*r*pp/p
    v = .5*ap/r-u
    w = np.sqrt(bg['K'])/(g*p)
    # Dots denote derivatives along e0, not x.
    du = .25*ap*pp/p + .5*a*(ppp/p-(pp/p)**2)
    dw = -r*w*(gp/g+pp/p)
    for q in range(len(x)):
        i, j, l = u[q], v[q], w[q]/2
        connection = np.array([[[0., 0., 0.], [0., 0., -l], [0., l, 0.]],
                               [[0., -i, -l], [i, 0., 0.], [l, 0., 0.]],
                               [[0., -l, -j], [l, 0., 0.], [j, 0., 0.]]])
        # Combine dv + (u+v)v = A''/2 - du - (u+v)u before evaluating
        # so terms of order 1/A cancel analytically at the axes.
        r11 = -du[q]-(i+j)*i+2*l*l
        ric = np.diag([-.5*app[q]+2*i*j-2*l*l, r11, -.5*app[q]-r11])
        ric[1, 2] = ric[2, 1] = -.5*dw[q]-2*i*l
        dg = np.array([r[q]*gp[q], 0., 0.])
        k = np.array([0., -t[q], 0.])
        dk = -2*t[q]*np.array([[0., i, l], [-i, 0., 0.], [-l, 0., 0.]])
        c = -dk-2/g[q]*(np.outer(dg, k)-np.outer(k, dg))
        yield g[q], p[q], r[q], dg, connection, ric, k-dg, c


def assemble(bg, degree=20, nq=None):
    """Raw projected angular matrix, prior to any symmetrization."""
    if degree < 2:
        raise ValueError("Use degree >= 2")
    nq = max(64, 2*degree+10) if nq is None else nq
    if nq < degree+1:
        raise ValueError("Quadrature must integrate the mass exactly")
    x, weights = roots_legendre(nq)
    values, slopes = trial(x, degree)
    size = values.shape[1]
    matrix = np.zeros((size, size))
    for weight, u, up, data in zip(weights, values, slopes, geometry(bg, x)):
        g, p, r, dg, gam, ric, beta, c = data
        d = gam @ u[:, None] - u[:, None] @ gam
        d[:, 0] += r*up-(dg[0]/g)*u  # D = G nabla Y
        div = np.einsum('naab->nb', d)
        # Symmetrization and pure trace terms are implicit in contraction
        # against the symmetric trace-free test functions.
        lower = ((6-4*p/g+2*g+g*np.trace(ric))*u
                 + (6*g*ric+c) @ u + 2*beta[:, None]*div[:, None, :]
                 - 2*np.einsum('c,nacb->nab', beta, d))
        matrix += weight*(g*np.einsum('iabc,jabc->ij', d, d)
                          + np.einsum('iab,jab->ij', u, lower))
    return matrix


def strong_residuals(bg, degree, values, vectors, nq=None):
    """L²(G² dx) strong equation residuals for columns of coefficients.

    Evaluate the original differential expression pointwise, including
    analytic second derivatives and a new quadrature rule. No projection
    back into the trial space is used.
    """
    x, weights = roots_legendre(nq or (2*degree+35))
    j, s, _ = zip(*channels(degree))
    j, s = np.array(j), np.array(s)
    u, up = trial(x, degree)
    y = x[:, None]
    d = 1-y*y
    upp = (2*y[..., None, None]*up
           - (j*(j+1)-s*s/d)[..., None, None]*u)/d[..., None, None]
    f, fp, fpp = [np.einsum('qjab,jn->qnab', a, vectors) for a in (u, up, upp)]
    return _pointwise(bg, x, weights, f, fp, fpp, values)


def fourier_residuals(bg, left, right, degree=36, count=5):
    """Test eigenpairs from fourier.py against the intrinsic strong equation."""
    import fourier
    h, kappa = fourier.assemble(bg, left, right, degree)
    values, vectors = np.linalg.eigh(.5*(h+h.conj().T))
    values = values[:count]
    vectors = vectors[:, :count].reshape(5, degree+1, count)
    x, weights = roots_legendre(2*degree+35)
    u, up = fourier.radial(x, left, right, degree)
    # Sturm--Liouville form of the Jacobi ODE after the pole weights.
    spin = np.arange(-2, 3)[:, None]
    l, r = abs(left-spin), abs(right-spin)
    j = np.arange(degree+1)+(l+r)/2
    y = x[:, None, None]
    upp = (2*y*up+(l*l/(2*(1+y))+r*r/(2*(1-y))-j*(j+1))*u)/(1-y*y)
    # Radial, horizontal, fibre -> radial, fibre, horizontal.
    t = fourier.tensors()[:, [0, 2, 1]][:, :, [0, 2, 1]]
    f, fp, fpp = [np.einsum('qsj,sjn,sab->qnab', arr, vectors, t)
                  for arr in (u, up, upp)]
    p1, horizontal = fourier.wave(bg, x, left, right)
    p = bg['P'](x)
    a = (1-x*x)*bg['B'](x)/bg['G'](x)
    phase = 1j*np.stack([np.zeros_like(x), p1/np.sqrt(p), horizontal*np.sqrt(p/a)], axis=1)
    residuals = _pointwise(bg, x, weights, f, fp, fpp, values, phase, kappa)
    return values, residuals


def _pointwise(bg, x, weights, f, fp, fpp, values, phase=None, kappa=0.):
    gs, ps, bs = (bg[k] for k in ('G', 'P', 'B'))
    g1, p1 = gs.deriv()(x)/gs(x), ps.deriv()(x)/ps(x)
    g2 = gs.deriv(2)(x)/gs(x)-g1*g1
    ap = ((1-x*x)*(bs.deriv()(x)-bs(x)*g1)-2*x*bs(x))/gs(x)
    residual = np.zeros(len(values))
    for q, (g, p, r, dg, gam, ric, beta, c) in enumerate(geometry(bg, x)):
        a, b = f[q], fp[q]
        h = b-g1[q]*a
        da = gam @ a[:, None] - a[:, None] @ gam
        da[:, 0] += r*h
        if phase is not None:
            da += phase[q, :, None, None]*a[:, None]
        g0dot = -r*(g1[q]+p1[q])*gam[0]
        # e0 derivative of G nabla_0 Y
        dd = (r*r*(fpp[q]-g1[q]*b-g2[q]*a) + ap[q]*h/2
              + (g0dot@a-a@g0dot) + r*(gam[0]@b-b@gam[0]))
        rough = -g*(dd+np.sum(gam@da-da@gam, axis=1)
                    + (ap[q]/(2*r)+2*dg[0]/g)*da[:, 0])
        if phase is not None:
            rough -= g*np.einsum('i,niab->nab', phase[q], da)
        # The 3D Riemann contraction includes a pure trace term here.
        curvature = 6*g*(ric@a) - 2*g*np.einsum('ab,nab->n', ric, a)[:, None, None]*np.eye(3)
        drift = (c@a + 2*np.einsum('a,nccb->nab', beta, da)
                 - 2*np.einsum('c,nacb->nab', beta, da))
        eq = (rough + curvature + drift
              + (6-kappa**2-4*p/g+2*g+g*np.trace(ric)-values)[:, None, None]*a)
        eq = .5*(eq+eq.transpose(0, 2, 1))
        residual += weights[q]*np.sum(np.abs(eq)**2, axis=(1, 2))
    return np.sqrt(residual)


def spectrum(bg, degree=20, nq=None):
    """Increasing real eigenvalues of the finite-dimensional approximation."""
    matrix = assemble(bg, degree, nq)
    skew = np.max(np.abs(matrix-matrix.T))
    if not np.isfinite(skew) or skew > 2.e-9:
        raise ArithmeticError(f"Projected operator asymmetry {skew}")
    return np.linalg.eigvalsh(.5*(matrix+matrix.T))


def homogeneous(m, j):
    """Exact harmonic block eigenvalues from (B.58) and special j=0,1."""
    x = m/(1-3*m)
    a = 4+12*x
    s = 4*j*(j+1)
    d = 4+6*x
    f, h, b = s+24+32*x, s+16+24*x, s-8
    if j == 0:
        return np.array([f/a])
    t, v = np.sqrt(12*s*d), np.sqrt(4*b*d)
    block = np.array([[f, t, 0.], [t, h, v], [0., v, b]])
    if j == 1:
        block = block[:2, :2]
    return np.sort(np.r_[np.linalg.eigvalsh(block), np.linalg.eigvalsh(block[1:, 1:])])/a


def witness(bg, nq=64):
    """Fixed integer trial for each of n1_-6, n0_s0.12. Requires no eigensolve."""
    if bg['n'] == 1:
        degree = 5
        c = np.array([0, 2, 6, 6, 0, 0, 0, 0, 0, -136, 159, -117, -53, 188,
                      0, 0, 0, 0, 0, -3, 5, 0, -4, 3])
    elif bg['n'] == 0:
        degree = 6
        c = np.array([19, 80, -82, 65, 94, -123, 82, 74, -177, -33, 34, -27, 1, 35,
                      13, -14, 11, 3, -13, -4, 5, -2, -3, 2, 2, -2, 0, 2, -1])
    else:
        raise ValueError("No fixed trial for this order")
    return np.einsum('i,ij,j->', c, assemble(bg, degree, nq), c)/np.dot(c, c)


def diagnostics(bg, degree=36, count=5):
    """Low spectrum, convergence and residual diagnostics for one background."""
    h = assemble(bg, degree)
    skew = np.max(np.abs(h-h.T))
    if not np.isfinite(skew) or skew > 2.e-9:
        raise ArithmeticError(f"Projected operator asymmetry {skew}")
    a, b = np.linalg.eigh(.5*(h+h.T))
    a, b = a[:count], b[:, :count]
    residual = strong_residuals(bg, degree, a, b)
    change = np.max(abs(spectrum(bg, degree-8)[:count]-a))
    return [*a, skew, change, residual[0], np.max(residual)]


def check_homogeneous(degree=12):
    """Check all eigenvalues within each j, cross-j entries, and mass."""
    from backgrounds import kerr
    x, w = roots_legendre(64)
    u, _ = trial(x, degree)
    mass = np.einsum('q,qnab,qmab->nm', w, u, u)
    mass_err = np.max(abs(mass-np.eye(len(mass))))
    j = np.array([j for j, _, _ in channels(degree)])
    mixed = err = 0.
    for m in (.012, 3/14, 7/26, .31):
        h = assemble(kerr(m), degree)
        mixed = max(mixed, np.max(abs(h[j[:, None] != j])))
        for k in range(degree+1):
            b = h[j == k][:, j == k]
            eig = np.linalg.eigvalsh(.5*(b+b.T))
            err = max(err, np.max(abs(eig-homogeneous(m, k))))
    if max(mass_err, mixed, err) > 2.e-9:
        raise ArithmeticError((mass_err, mixed, err))
    print(f"max errors: mass {mass_err:.3g}, cross-j {mixed:.3g}, eigenvalue {err:.3g}")


def main():
    import csv
    import json
    from backgrounds import HERE, load
    check_homogeneous()
    cases = {}
    for file in ('profiles.json', 'audit_profiles.json', 'fourier_profiles.json'):
        path = HERE/file
        for name in json.loads(path.read_text()):
            cases[name] = load(name, path)
    fields = ['case', 'N', 'lambda1', 'lambda2', 'lambda3', 'lambda4', 'lambda5',
              'raw_asymmetry', 'change_28_to_36_max5', 'strong_residual_1',
              'strong_residual_max5', 'fixed_trial']
    rows = []
    for key, bg in cases.items():
        result = diagnostics(bg)
        if not np.all(np.isfinite(result)) or result[-1] > 1.e-7:
            raise ArithmeticError(f"Strong equation check failed for {key}: {result}")
        q = ''
        if key.startswith(('n1_-6_N', 'n0_s0.12_N')):
            q = witness(bg)
            if not q < -.2502 or abs(q-witness(bg, 96)) > 1.e-10:
                raise ArithmeticError(f"Trial check failed for {key}: {q}")
            q = f'{q:.14g}'
        rows.append([key, bg['N'], *[f'{x:.14g}' for x in result], q])
        print(f'{key:20s} {result[0]:+.13f}   ||r1|| = {result[-2]:.2e}   {q}')
    with (HERE/'weyl.csv').open('w', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(fields)
        writer.writerows(rows)
    # An independent differential check of the Fourier eigenfunctions.
    rows = []
    for key, bg in cases.items():
        if key != 'n0_1' and not key.endswith('_N80'):
            continue
        for a in (1, 2):
            eig, res = fourier_residuals(bg, a, -a)
            if not np.isfinite(res).all() or np.max(res) > 1.e-7:
                raise ArithmeticError(f"Fourier residual check failed for {key}, {a}: {res}")
            rows.append([key, a, -a, *[f'{x:.14g}' for x in (*eig, res[0], np.max(res))]])
    with (HERE/'weyl_fourier.csv').open('w', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['case', 'a', 'b', *fields[2:7], *fields[9:11]])
        writer.writerows(rows)


if __name__ == '__main__':
    main()
