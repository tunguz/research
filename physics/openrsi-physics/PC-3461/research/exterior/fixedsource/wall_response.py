"""Stationary vacuum metric variations with frozen source on the outer patch.

A linearized solve takes an infinitesimal change of the induced metric on the
matching surface to the change of extrinsic curvature. This is an interface
test, not a quasinormal-mode problem. See README.md for the gauges and scope.
"""
from pathlib import Path
import sys
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy import linalg
from scipy.special import eval_legendre

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "finite"))
from drive import register
from axes import _source
from match import collar, cut, ratios
from deturck import metric, reference, residual
from gram import normalized, einstein, spin_density
from solve import Problem, sample, mesh

EPS = 1e-24


def peak(x):
    return abs(x).max()


def curv(g, B, K, meridian):
    """Orthonormal entries in a triangular frame, holomorphic for complex step."""
    b = g[:, 1, 1]
    H = g[:, 1, 2]/b
    D = g[:, 2, 2]-b*H*H
    V = (g[:, 0, 2]-H*g[:, 0, 1])/D
    W = g[:, 0, 1]/b-H*V
    lapse = np.sqrt(-g[:, 0, 0]+W*g[:, 0, 1]+V*g[:, 0, 2])
    M = np.zeros_like(g)
    M[:, 0, 0] = 1/lapse
    M[:, 1, 0], M[:, 2, 0] = -W/lapse, -V/lapse
    M[:, 1, 1] = 1/np.sqrt(b)
    M[:, 1, 2], M[:, 2, 2] = -H/np.sqrt(D), 1/np.sqrt(D)
    k = M.transpose(0, 2, 1) @ K @ M
    return np.column_stack((k[:, 0, 0], k[:, 1, 1], k[:, 2, 2], meridian,
                            k[:, 0, 1], k[:, 0, 2], k[:, 1, 2]))


def polar(p, y, z, mu):
    zz, uu = mesh(z, mu)
    f = sample(p.z, p.u, z, mu, y)
    return metric(p.s, zz, uu, f)[:2]


def wall(p, y, mu):
    G, h = polar(p, y, p.z[:1], mu)
    v = curv(*cut(G, h, mu*0, mu*0))
    j = spin_density(G[0], G[1], h[0])[:, 0]
    return v, j


def exact_kerr(p, mu, ds):
    """Vary s at fixed y=x-s. Keep the rotating frame fixed at infinity."""
    z, s = p.z[0], p.s
    r = s+ds
    y = s*z/(1-z)
    x = y+r
    d = r*r*(1+2*r)
    Om = np.sqrt((1+2*r)/(2*r))
    Om0 = np.sqrt((1+2*s)/(2*s))
    b = x+d/x
    W = Om0-Om*(r*r+d)/(x*x+d)
    N = y*y*(y+1+3*r)/(x*x+d)
    A = x/(4*(y+1+3*r))
    dN = N*(2/y+1/(y+1+3*r)-2*x/(x*x+d))
    db = 1-d/x**2
    dW = 2*x*Om*(r*r+d)/(x*x+d)**2
    q = 1-mu**2
    u = np.column_stack((np.full_like(mu, W, dtype=np.result_type(W, mu)), mu*0+1, mu/2))
    du = u*0
    du[:, 0] = dW
    G = b*u[:, :, None]*u[:, None, :]
    G[:, 0, 0] -= N
    G[:, 2, 2] += x*q/4
    dG = (db*u[:, :, None]*u[:, None, :] +
          b*(du[:, :, None]*u[:, None, :]+u[:, :, None]*du[:, None, :]))
    dG[:, 0, 0] -= dN
    dG[:, 2, 2] += q/4
    fac = y/(2*np.sqrt(A))
    B = x/(4*q)
    bc = ratios(s, z, mu, G, B)
    K = curv(G, B, dG*fac, np.full_like(mu, fac/x, dtype=G.dtype))
    J = 2*np.sqrt(2*r**3*(1+r)**2*(1+2*r))
    return bc, K, J


def ref_grid(p, delta):
    ramp = ((p.z-p.z[0])/(1-p.z[0]))[:, None, None]**3
    return p.initial+1j*EPS*ramp*delta


def solve_columns(p, y, bc, source=None):
    """Freeze the reference, wall position and all nine outer fields."""
    f = p.jet(y)
    R, I = p.operator(f)
    jac = p.jac(f, I)
    ids = np.flatnonzero(p.active)
    anorm = np.linalg.norm(jac, 1)
    lu, piv = linalg.lu_factor(jac, overwrite_a=True)
    rcond, info = linalg.lapack.dgecon(lu, anorm)
    assert info == 0
    d = np.zeros((len(bc),)+y.shape)
    d[:, 0] = bc
    d[:, 0, :, [0, 2]] = 0
    if source is not None:
        d[0, -1] = source
    def op(v):
        initial = p.ref
        try:
            if np.any(v[-1]):
                ref = ref_grid(p, v[-1])
                p.ref = reference(p.s, p.zz, p.uu, p.jet(ref))
            return p.operator(p.jet(y+EPS*1j*v))[0].imag.ravel()[ids]/EPS
        finally:
            p.ref = initial
    rhs = -np.column_stack([op(v) for v in d])
    sol = linalg.lu_solve((lu, piv), rhs)
    for v, col in zip(d, sol.T):
        v[p.part][p.active] = col
        if source is None:
            assert np.count_nonzero(v[-1]) == 0
    err = max(peak(op(v)) for v in d)
    return d, dict(cond1=1/rcond, lin=err, bgcoll=peak(R))


def diagnostics(p, y, dy, mu, wt):
    """Differentiate all physical Einstein rows away from collocation nodes."""
    v = (1+np.cos(np.pi*(np.arange(p.n)+.5)/p.n))/2
    rz = np.exp(np.log(p.z[0])*v**getattr(p, 'power', 1))
    ru = np.linspace(0, .995, 21)
    z, u = mesh(rz, ru)
    f = sample(p.z, p.u, rz, ru, y+1j*EPS*dy)
    background_ref = ref_grid(p, dy[-1]) if np.any(dy[-1]) else p.initial
    ref = reference(p.s, z, u, sample(p.z, p.u, rz, ru, background_ref))
    G, h, _ = metric(p.s, z, u, f)
    Eg, Eh = einstein(*G, *h)
    def normed(a, b):
        return max(peak(z) for z in normalized(G[0].real, h[0].real, a, b))
    phys = normed(Eg.imag/EPS, Eh.imag/EPS)
    background = normed(Eg.real, Eh.real)
    xi = residual(p.s, z, u, f, ref, True)[1].imag/EPS
    xilen = np.sqrt(peak(np.einsum('pi,pij,pj->p', xi, h[0].real, xi)))
    r = np.exp(np.linspace(1, .1, 8)*np.log(p.z[0]))
    G, h = polar(p, y+1j*EPS*dy, r, mu)
    J = spin_density(G[0], G[1], h[0])[:, 0].imag.reshape(len(r), -1)@wt/EPS
    return dict(ein=phys, xi=xilen, bgphys=background, dJ=J[0], drift=np.ptp(J))


def kerr_control(n=24, m=6, zc=.4, power=2):
    p = Problem(0., n, m, s=1.4, depth=-np.log(zc))
    from stretch import remesh
    p.depth = -np.log(zc)
    remesh(p, power)
    y = np.zeros_like(p.initial)
    p.initial[:] = 0
    p.ref = reference(p.s, p.zz, p.uu, p.jet(y))
    mu, wt = leggauss(2*m+8)
    bc = exact_kerr(p, p.u, 1j*EPS)[0].imag/EPS
    D, vals = solve_columns(p, y, [bc])
    d = D[0]
    k, j = wall(p, y+1j*EPS*d, mu)
    _, k0, j0 = exact_kerr(p, mu, 1j*EPS)
    vals.update(diagnostics(p, y, d, mu, wt))
    vals.update(jump=peak((k-k0).imag/EPS), dJerr=abs((wt@j-j0).imag/EPS))
    return vals


def data(tau, n, m, zc, s=None, N=32):
    register(tau)
    p = Problem(tau, n, m, s=s, depth=-np.log(zc))
    p.N, p.clock = N, 1.
    return p


def load(path):
    with np.load(path) as arr:
        p = data(float(arr["tau"]), len(arr["z"])-1, len(arr["u"]),
                 arr["z"][0], s=float(arr["s"]), N=int(arr["N"]))
        from stretch import remesh
        p.depth = float(arr["depth"])
        remesh(p, int(arr.get("power", 1)))
        p.clock = float(arr["clock"])
        p.initial = arr["initial"].copy()
        y = arr["y"].copy()
        assert np.allclose(p.z, arr["z"], atol=1e-13, rtol=0)
        assert np.allclose(p.u, arr["u"], atol=1e-13, rtol=0)
        p.ref = reference(p.s, p.zz, p.uu, p.jet(p.initial))
    return p, y


def throat(p, tau, mu):
    """Horizon-normalized cut, frozen grid and scale s."""
    register(tau)
    u = np.r_[p.u, mu]
    values = cut(*collar(tau, p.s, p.z[0], u, p.clock, p.N))
    g, B = values[:2]
    fields = ratios(p.s, p.z[0], u, g, B)
    K = curv(*values)[p.m:]
    J = 2*_source()[tau][1]["j_left"]
    return fields[:p.m], K, J


def amplitude_data(p, mu, step):
    def difference(h):
        plus = throat(p, p.tau+h, mu)
        minus = throat(p, p.tau-h, mu)
        return [(a-b)/(2*h) for a,b in zip(plus, minus)]
    d1, d2 = difference(step), difference(step/2)
    derivative = [(4*b-a)/3 for a, b in zip(d1, d2)]
    err = max(peak(np.asarray(b-a))/3 for a,b in zip(d1,d2))
    return (*derivative, err)


def columns(p, bc, dtau):
    """Independent changes of horizon, log(clock), and rigid angular offset."""
    dc, dw = np.zeros_like(dtau), np.zeros_like(dtau)
    dc[:, 3] = 2
    dc[:, 7] = 1+bc[:, 7]
    dc[:, 8] = bc[:, 8]
    s, z = p.s, p.z[0]
    x = s/(1-z)
    W0 = np.sqrt((1+2*s)/(2*s))*(x*x-s*s)/(x*x+s*s*(1+2*s))
    dw[:, 7] = 1/W0
    return np.stack([dtau, dc, dw])


def test(p, y, step=.002, source=None):
    mu, wt = leggauss(2*p.m+8)
    b0, k0, j0 = throat(p, p.tau, mu)
    d0, dk, dj, err = amplitude_data(p, mu, step)
    bc = columns(p, b0, d0)
    D, vals = solve_columns(p, y, bc, source)
    vals["fd"] = err
    cols = []
    for v in D:
        k, j = wall(p, y+1j*EPS*v, mu)
        cols.append((k.imag/EPS, wt@j.imag/EPS))
    jumps = np.stack([k for k, j in cols], axis=-1)
    jumps[:, :, 0] -= dk
    flux = np.array([j for k, j in cols])
    flux[0] -= dj
    clock = .5*wt @ jumps[:, 0, :]
    hopf4 = 4.5*(wt*eval_legendre(4, mu)) @ jumps[:, 1, :]
    moment = np.stack([flux, clock, hopf4])
    vector = np.r_[1., np.linalg.solve(moment[:2, 1:], -moment[:2, 0])]
    d = np.einsum("i,ijkl->jkl", vector, D)
    # Weighted Frobenius norm of all wall curvature jumps.
    weights = np.sqrt(wt[:, None]*np.array([1, 1, 1, 1, 2, 2, 2])/2)
    J = (jumps*weights[:, :, None]).reshape(-1, 3)
    least = np.r_[1., np.linalg.lstsq(J[:, 1:], -J[:, 0], rcond=None)[0]]
    induced = np.ones_like(b0, dtype=bool)
    induced[:, [0, 2]] = False
    k1, j1 = wall(p, y, mu)
    vals.update(bgwall=peak((b0-y[0])[induced]), bgjump=peak(k1-k0),
                bgflux=wt@j1-j0, dt=dj, dclock=vector[1], domega=vector[2],
                det=np.linalg.det(moment), frame_cond=np.linalg.cond(moment[:2, 1:]),
                hopf4=hopf4@vector, jump=peak(jumps@vector),
                rms=np.linalg.norm(J@vector), minimum=np.linalg.norm(J@least))
    vals.update(diagnostics(p, y, d, mu, wt))
    return vals, d, moment, vector
