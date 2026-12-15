"""Evaluate the reconstructed non-Kerr metric perturbation at T=0.

The output coframe is (r dv, dr/r, e^i_A(dx^A+r K^A dv)), with the
three spatial coframe entries ordered radial, horizontal, fibre.
See README.md for phase, frame, and data conventions.
"""
from functools import lru_cache
from pathlib import Path
import csv
import sys
import numpy as np
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'spectrum'))
from backgrounds import load
from fourier import assemble, tensors, radial, wave


@lru_cache(maxsize=12)
def eigenmode(tau, degree=36):
    name,file,a = {-6:('n1_-6_N64','audit',0),4:('n1_4_N80','fourier',2)}[tau]
    bg = load(name,HERE.parent/'spectrum'/(file+'_profiles.json'))
    M,km = assemble(bg,a,-a,degree,max(68,degree*2+20))
    assert abs(km)<1.e-13 and np.max(np.abs(M-M.conj().T))<1.e-8
    w,V = np.linalg.eigh((M+M.conj().T)/2)
    assert w[0]<-.25
    p1,p2 = wave(bg,np.zeros(1),a,-a)
    assert abs(p1)<1.e-13
    # Fix a global phase using the largest spin-zero coefficient, or if
    # the spin-zero component vanishes, the largest coefficient of all.
    c = V[:,0].reshape(5,-1)
    u = c[2,np.argmax(abs(c[2]))]
    if abs(u)<1.e-6:
        u = c.ravel()[np.argmax(abs(c))]
    return bg,a,-p2[0],w[0],c*(u.conjugate()/abs(u))


def tensor_derivatives(x,a,c):
    """Reflected GY and two x derivatives from the Jacobi equation."""
    w,dx = radial(np.array([x]),a,-a,c.shape[1]-1)
    w,dx = w[0],dx[0]
    s = np.arange(-2,3)[:,None]
    l,r = abs(a-s),abs(a+s)
    n = np.arange(c.shape[1])[None,:]
    t = l/(2*(1+x))-r/(2*(1-x))
    dt = -l/(2*(1+x)**2)-r/(2*(1-x)**2)
    v = dx-t*w
    ddx = (t*t+dt)*w+2*t*v-((l-r-(l+r+2)*x)*v+n*(n+l+r+1)*w)/(1-x*x)
    signs = np.array([1.,-1.,-1.])
    basis = tensors()*np.outer(signs,signs)
    return np.einsum('jsn,sn,sab->jab',np.stack((w,dx,ddx)),c,basis)


def angular_fields(tau,x,degree=36):
    """Complex frame coefficients Y, Z and L. The Fourier phase is omitted."""
    if not -1<x<1:
        raise ValueError('Use a regular interior frame point, -1 < x < 1.')
    bg,a,p,lam,c = eigenmode(tau,degree)
    Y,Yx,Yxx = tensor_derivatives(x,a,c)
    g,b,P = (bg[k] for k in ('G','B','P'))
    G,G1,G2 = g(x),g.deriv()(x),g.deriv(2)(x)
    B,B1,B2 = b(x),b.deriv()(x),b.deriv(2)(x)
    P0,P1,P2 = P(x),P.deriv()(x),P.deriv(2)(x)
    A = (1-x*x)*B/G
    A1 = ((1-x*x)*B1-2*x*B-G1*A)/G
    A2 = ((1-x*x)*B2-4*x*B1-2*B-2*G1*A1-G2*A)/G
    u,t = np.sqrt(A),np.sqrt(P0)
    u1,t1 = A1/(2*u),P1/(2*t)
    u2 = A2/(2*u)-u1*u1/u
    alpha = u*P1/(2*P0)
    alpha1 = (u1*P1+u*(P2-P1**2/P0))/(2*P0)
    twist = np.sqrt(bg['K'])/(2*G*P0)
    twist1 = -twist*(G1/G+P1/P0)
    def connection(m,h,f):
        return np.array([[[0,0,0],[0,0,f],[0,-f,0]],
                         [[0,-h,-f],[h,0,0],[f,0,0]],
                         [[0,-f,-m],[f,0,0],[m,0,0]]])
    conn = connection(alpha,u1-alpha,twist)
    conn1 = connection(alpha1,u2-alpha1,twist1)
    q = 1j*p*t/u
    q1 = q*(t1/t-u1/u)
    def rot(M,T):
        d = np.einsum('ijk,kl->ijl',M,T)
        return np.einsum('iij->j',d+d.swapaxes(-1,-2))
    div = u*Yx[0]+q*Y[1]+rot(conn,Y)
    div1 = u*Yxx[0]+u1*Yx[0]+q*Yx[1]+q1*Y[1]+rot(conn1,Y)+rot(conn,Yx)
    C = t*Y[2]
    C1 = t*Yx[2]+t1*Y[2]
    Z = C+G*div
    Z1 = C1+G1*div+G*div1
    W = C-u*G1*Y[0]
    W1 = C1-(u1*G1+u*G2)*Y[0]-u*G1*Yx[0]
    def divergence(D,D1):
        return u*D1[0]+q*D[1]+u1*D[0]
    L = t*Z[2]+divergence(G*Z,G1*Z+G*Z1)+G*divergence(W,W1)
    return Y,Z,L


# A translated and mollified first Dirichlet eigenfunction in y = log r.
width = 160
freq = np.pi/width


def bump(x):
    return np.exp(-1/(1-x*x)) if abs(x)<1 else 0.


normalization = quad(bump,-1,1,epsabs=2.e-14,epsrel=2.e-14)[0]


def mollifier(x):
    v = bump(x)/normalization
    return v, (-2*x*v/(1-x*x)**2 if abs(x)<1 else 0.)


@lru_cache(maxsize=1000)
def envelope(y):
    """z and its first three y derivatives, including the smoothed edges."""
    left,right = y-width/2,y+width/2
    a,b = max(-1.,left),min(1.,right)
    if a>=b:
        return (0.,)*4
    def integrate(fun):
        return quad(lambda s: bump(s)*fun(freq*(y-s)),a,b,
                    epsrel=3.e-14,epsabs=2.e-14)[0]/normalization
    z,z1 = integrate(np.cos),-freq*integrate(np.sin)
    e,e1 = (np.array(mollifier(left))+np.array(mollifier(right)))*freq
    return z,z1,e-freq**2*z,e1-freq**2*z1


def packet(y,lam):
    """[f, F/r, J/r²] and 1/r times their Killing derivatives on T=0.

    Also returns r² times the second r derivative of f at fixed v.
    """
    z,z1,z2,z3 = envelope(y)
    if abs(y)>=width/2+1:
        return np.zeros(3),np.zeros(3),0.
    d = z2-(lam+.25)*z
    d1 = z3-(lam+.25)*z1
    s = np.exp(-y/2)
    a = (z1-.5*z)/lam
    b = d/lam
    return (s*np.array([z,a,(2*a-z-2*b)/(2-lam)]),
            s*np.array([0.,b,(-d-2*d1)/(lam*(2-lam))]),
            s*(2*z2-2*z1+(.5-lam)*z))


def initial(tau,x,y,phi2=0.,degree=36):
    """Return real h, its Killing derivative and the radiative Weyl block.

    y=log r, phi2 is the ingoing shear-coordinate angle, not a primitive
    period-2π angle. The Weyl block uses r∂r at fixed v twice.
    """
    _,_,p,lam,_ = eigenmode(tau,degree)
    coeff,deriv,rr = packet(y,lam)
    Y,Z,L = angular_fields(tau,x,degree)
    phase = np.exp(1j*p*phi2)
    def combine(f,a,b):
        h = np.zeros((5,5),dtype=complex)
        h[0,0] = b*L
        h[0,2:] = h[2:,0] = -a*Z
        h[2:,2:] = f*Y
        return (phase*h).real
    return (combine(*coeff),np.exp(y)*combine(*deriv) if deriv.any() else np.zeros((5,5)),
            -.5*rr*(phase*Y).real)


if __name__=='__main__':
    cols = [(i,j) for i in (0,2,3,4) for j in (0,2,3,4) if j>=i]
    rad = [(i,j) for i in range(3) for j in range(i,3)]
    with (HERE/'initial.csv').open('w',newline='') as f:
        out = csv.writer(f,lineterminator='\n')
        out.writerow(['tau','x','log_r','phi2','lambda','p2']+
            [f'{k}_{i}{j}' for k in ('h','dt_h') for i,j in cols]+
            [f'weyl_{i+2}{j+2}' for i,j in rad])
        for tau in (-6,4):
            _,_,p,lam,_ = eigenmode(tau)
            for x in (-.8,-.35,0.,.35,.8):
                for phi in ([0.] if not p else [0.,np.pi/(2*p)]):
                    for y in (-82.,-80.,-40.,0.,40.,80.,82.):
                        h,w,R = initial(tau,x,y,phi)
                        assert abs(np.trace(h[2:,2:]))<1.e-12*(1+np.max(abs(h)))
                        out.writerow([tau,x,y,phi,lam,p]+[t[i,j] for t in (h,w) for i,j in cols]+
                                     [R[i,j] for i,j in rad])
            print('tau',tau,'lambda',lam,'phase p2',p)
