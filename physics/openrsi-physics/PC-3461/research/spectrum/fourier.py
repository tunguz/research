"""Gravitational angular eigenvalues in a fixed integral S^3 Fourier sector.

Use (a,b) for the two positive-spin primitive axes of ../physics.md.
The returned kappa is k^I m_I in Durkee--Reall (2.20), k = -d/dphi^1.
"""
import numpy as np
from numpy.polynomial import Chebyshev
from scipy.special import eval_jacobi, roots_legendre, gammaln


def wave(bg, x, a, b):
    """Frequencies of d/dphi^1 and d/dphi^2 - omega d/dphi^1."""
    G, B, P = [bg[k] for k in ('G', 'B', 'P')]
    end = np.array([-1., 1.])
    ell = G(end)*np.sqrt(P(end))/B(end)
    # Integrate the twist with omega(-1) = 0. Use oversampling to handle
    # the reciprocals in the derivative without polynomial division.
    wp = Chebyshev.interpolate(lambda t: np.sqrt(bg['K'])/(G(t)*P(t)**2), 120)
    omega = wp.integ(lbnd=-1.)
    length = omega(1.)
    D = 4*(1-G.integ(lbnd=-1.)(1.))/np.sqrt(bg['K'])
    if not np.isclose(length, D, atol=1.e-12, rtol=2.e-8):
        raise ValueError(f'Inconsistent twist span: {length} versus {D}')
    p2 = a/ell[0]
    p1 = (p2 + b/ell[1])/length
    return p1, p2-p1*omega(x)


def tensors():
    """Orthonormal spin states in the radial, horizontal, fibre frame."""
    u = np.array([1., 1j, 0.])/np.sqrt(2.)
    v = np.array([0., 0., 1.])
    t = (np.outer(u, v)+np.outer(v, u))/np.sqrt(2.)
    w = np.outer(u,u)
    return np.array([w.conj(), t.conj(), np.diag([-1.,-1.,2.])/np.sqrt(6.), t, w])


def radial(x, a, b, degree):
    """Jacobi basis for GY. degree is maximum polynomial index per spin."""
    x = x[:,None,None]
    s = np.arange(-2,3)[None,:,None]
    n = np.arange(degree+1)[None,None,:]
    r, l = abs(b-s), abs(a-s)
    log_norm2 = ((r+l+1)*np.log(2.)-np.log(2*n+r+l+1)
                 +gammaln(n+r+1)+gammaln(n+l+1)-gammaln(n+r+l+1)-gammaln(n+1))
    weight = np.exp((l*np.log1p(x)+r*np.log1p(-x)-log_norm2)/2)
    p = eval_jacobi(n, r, l, x)
    dp = .5*(n+r+l+1)*(n>0)*eval_jacobi(np.maximum(n-1,0), r+1, l+1, x)
    return weight*p, weight*(dp+(.5*l/(1+x)-.5*r/(1-x))*p)


def assemble(bg, a, b, degree=16, nq=None):
    """Build the complex matrix before enforcing Hermiticity."""
    if not all(isinstance(k, (int, np.integer)) for k in (a,b)):
        raise ValueError('Smooth modes on S^3 require integer angular labels.')
    nq = nq or max(64, 2*degree+abs(a)+abs(b)+16)
    if nq < degree+1+(abs(a)+abs(b)+5)//2:
        raise ValueError('Quadrature would not integrate the mass matrix exactly.')
    x, weights = roots_legendre(nq)
    gs, bs, ps = [bg[k] for k in ('G','B','P')]
    g, B, P = gs(x), bs(x), ps(x)
    gp, bp, pp = gs.deriv()(x), bs.deriv()(x), ps.deriv()(x)
    A = (1-x*x)*B/g
    dA = ((1-x*x)*bp-2*x*B-A*gp)/g
    U, V = np.sqrt(A), np.sqrt(P)
    p1, horizontal = wave(bg, x, a, b)
    alpha, twist = U*pp/(2*P), np.sqrt(bg['K'])/(2*g*P)
    beta = dA/(2*U)-alpha
    # Connection[i,c,d] = <D_i E_d, E_c>.
    conn = np.zeros((nq,3,3,3))
    conn[:,0,2,1] = -twist
    conn[:,1,1,0], conn[:,1,2,0] = beta, twist
    conn[:,2,1,0], conn[:,2,2,0] = twist, alpha
    conn = conn-conn.swapaxes(-1,-2)
    dG = np.zeros((nq,3))
    dG[:,0] = U*gp
    k = np.zeros_like(dG)
    k[:,2] = -V
    W = k-dG
    outer = lambda v, w: v[:,:,None]*w[:,None,:]
    Hess = conn[:,:,:,0]*dG[:,None,0,None]
    Hess[:,0,0] += A*gs.deriv(2)(x)+.5*dA*gp
    # Intrinsic Ricci from the horizon equation, Lambda = -1.
    scale = g[:,None,None]
    Ric = (outer(k,k)-outer(dG,dG))/(2*scale**2)+Hess/scale-np.eye(3)
    dk = np.zeros_like(Ric)
    dk[:,0,1], dk[:,0,2] = -2*V*twist, -2*V*alpha
    anti = dk+2*outer(dG,k)/scale
    anti = anti-anti.swapaxes(-1,-2)
    scalar = 6-p1**2-4*P/g+2*g+g*np.trace(Ric,axis1=1,axis2=2)

    # Derivatives of a unit basis tensor T_s, including the phase and
    # the correction from Y = (radial function) * T_s / G.
    T = tensors()
    C = conn[:,None]
    Z = C@T[:,None]-T[:,None]@C
    Z[:, :, 0] -= (U*gp/g)[:,None,None,None]*T
    Z[:, :, 1] += (1j*horizontal*V/U)[:,None,None,None]*T
    Z[:, :, 2] += (1j*p1/V)[:,None,None,None]*T
    X = np.zeros_like(Z)
    X[:, :, 0] = U[:,None,None,None]*T
    def first(D):
        div = np.einsum('qsiij->qsj', D)
        return 2*(W[:,None,:,None]*div[:,:,None,:]-np.einsum('qi,qsaij->qsaj',W,D))
    # Form the 5 x 5 blocks before multiplying the scalar functions. The
    # trace and skew parts of the output vanish against the test tensor.
    potential = scalar[:,None,None,None]*T+(6*scale*Ric-anti)[:,None]@T
    projected = lambda M: np.einsum('sij,qtij->qst',T.conj(),M)
    def grad(left, right):
        return scale*np.einsum('qsiab,qtiab->qst',left.conj(),right)
    f, fp = radial(x,a,b,degree)
    K01 = grad(Z,X)
    def block(left, matrix, right):
        return np.einsum('qsi,qst,qtj->sitj',left,weights[:,None,None]*matrix,right,
                         optimize=True)
    mat = (block(f,grad(Z,Z)+projected(potential+first(Z)),f)
           + block(f,K01+projected(first(X)),fp)
           + block(fp,K01.conj().swapaxes(1,2),f)
           + block(fp,grad(X,X),fp))
    return mat.reshape(5*(degree+1),-1), -p1


def spectrum(bg, a, b, degree=16, nq=None):
    H, kappa = assemble(bg, a, b, degree, nq)
    skew = np.max(np.abs(H-H.conj().T))
    if skew > 2.e-8:
        raise ArithmeticError(f'Angular matrix failed Hermiticity check: {skew}')
    return np.linalg.eigvalsh((H+H.conj().T)/2), kappa, skew
