"""Integral collocation for the first non-affine family and its Kerr match.

Use the regular unknowns w=W/tau and v=G''/tau, so the background solve
remains nonsingular at zero amplitude. No use of the angular eigenvalues.
"""
from functools import lru_cache
from pathlib import Path
import sys
import numpy as np
from numpy.polynomial import chebyshev as ch
from scipy.optimize import root

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from backgrounds import kerr

SEED = 3/14


@lru_cache(maxsize=4)
def operators(N):
    if N < 12 or N % 2:
        raise ValueError("use even degree N >= 12")
    x = np.cos(np.pi*np.arange(N+1)/N)
    x[N//2] = 0.
    A = ch.chebvander(x,N)
    F = np.linalg.inv(A)
    # Exact integrals of interpolants, both based at x=0.
    T1 = ch.chebvander(x,N+1) @ ch.chebint(F)
    T2 = ch.chebvander(x,N+2) @ ch.chebint(F,2)
    # Solve Q'' = forcing with Q(+-1)=0.
    H = T2 - np.outer((1+x)/2,T2[0]) - np.outer((1-x)/2,T2[-1])
    H1 = T1 - (T2[0]-T2[-1])/2
    # v degree N, w degree N-1. w is represented in coefficient space.
    W = A[:,:N]
    W1 = A[:,:N-1] @ ch.chebder(np.eye(N))
    return x,F,T1,T2,H,H1,W,W1


def match_kerr(jl,jr,guess):
    def spins(pair):
        m,z = pair
        b = 1-3*m
        a = np.sqrt(2*m*(m*m-z*z)*(1-2*m))/(b*b-z*z)
        def spin(y):
            return a*np.sqrt((m-y)*(1-2*m)*(1-m+y)/(m+y))/(b+y)
        return a,spin(z),spin(-z)
    def residual(pair):
        _,l,r = spins(pair)
        return np.array([np.log(l/jl),np.log(r/jr)])
    sol = root(residual,guess,tol=1e-12)
    if np.max(np.abs(sol.fun))>5e-13 or not np.isfinite(sol.fun).all():
        raise ValueError(f"spin match failed: {sol.message}, {guess}")
    return kerr(*sol.x),spins(sol.x)[0]


def solve(tau,a,N=32,spin_jac=False):
    x,F,T1,T2,H,H1,W,W1 = operators(N)
    def fields(u,tau=tau,a=a):
        v,coef,m,d = u[:N+1],u[N+1:-2],u[-2],u[-1]
        w,wp = W@coef,W1@coef
        g = m + tau*(a*x + T2@v)
        q,qp = H@(6*g-2),H1@(6*g-2)
        return v,w,wp,d,g,q,qp
    def equations(u,tau=tau,a=a):
        v,w,wp,d,g,q,qp = fields(u,tau,a)
        return np.r_[v-d-T1@(g*w), 10*v+q*wp+3*qp*w,w[N//2]-1]
    u0 = np.r_[SEED*x,1.,np.zeros(N-1),SEED,0.]
    dv,dc,dm,dd = np.split(np.eye(len(u0)),[N+1,2*N+1,2*N+2])
    dg = dm+tau*(T2@dv)
    dq,dqp = H@(6*dg),H1@(6*dg)
    dw,dwp = W@dc,W1@dc
    def jac(u):
        v,w,wp,d,g,q,qp = fields(u)
        return np.vstack([dv-dd-T1@(g[:,None]*dw+w[:,None]*dg),
                          10*dv+wp[:,None]*dq+q[:,None]*dwp+
                          3*(w[:,None]*dqp+qp[:,None]*dw),dw[N//2]])
    sol = root(equations,u0,jac=jac,tol=1e-12)
    defect = np.max(np.abs(sol.fun))
    if not np.isfinite(defect) or defect>1e-10:
        raise ValueError(f"profile failed: {tau=}, {a=}, {defect=}")
    def geometry(u,tau=tau,a=a):
        v,w,wp,d,g,q,qp = fields(u,tau,a)
        gp = tau*(a+T1@v)
        p = qp*gp+q*(tau*v-gp*gp/g)+2*g*(1-g)
        b = -x*qp/2
        b[1:-1] = q[1:-1]/(1-x[1:-1]**2)
        p1_axis = qp*(2*tau*v-gp*gp/g)+2*g*gp
        ks = (g*p*qp*p1_axis-2*g*g*p*p+p**3)[[0,-1]]
        K = ks.mean()
        # Positive rod lengths and scaled Komar data in ../physics.md.
        qm,qp_abs = qp[-1],-qp[0]
        U = (4-qm-qp_abs)/6
        width = 4*(1-U)/np.sqrt(K)
        lm,lp = 2*g[-1]*np.sqrt(p[-1])/qm,2*g[0]*np.sqrt(p[0])/qp_abs
        area = lm*lp*width/2
        jl,jr = area*lm*width*(qm+2*U)/4,area*lp*width*(qp_abs+2*U)/4
        return g,p,q,b,w,ks,K,area,jl,jr
    g,p,q,b,w,ks,K,area,jl,jr = geometry(sol.x)
    if spin_jac:
        # Implicit profile derivative, using complex steps for the partials.
        # geometry uses no absolute values, clipping or conjugate products.
        h = 1e-22
        args = ((tau+1j*h,a),(tau,a+1j*h))
        partial = np.column_stack([equations(sol.x,*v).imag/h for v in args])
        updates = np.linalg.solve(jac(sol.x),-partial)
        columns = []
        for v,du in zip(args,updates.T):
            *_,L,R = geometry(sol.x+1j*h*du,*v)
            columns.append([L.imag/(h*jl),R.imag/(h*jr)])
        return np.linalg.det(columns)/tau**2
    if min(min(g),min(b),min(p),min(w),K)<=0 or abs(ks[0]-ks[1])>1e-11:
        raise ValueError(f"inadmissible profile: {tau=}, {a=}, {ks=}")
    def series(y):
        return ch.Chebyshev(F@y).trim(2e-15)
    bg = dict(G=series(g),P=series(p),Q=series(q),B=series(b),K=K)
    z0 = tau*(a+3/140)
    # Dampen the initial Kerr slope when the O(tau) guess is large.
    z = 0.19*np.tanh(z0/0.19)
    matched,ak = match_kerr(jl,jr,(SEED,z))
    bg.update(area=area,j_left=jl,j_right=jr,amplitude=tau,tilt=a)
    matched.update(area=ak)
    return bg,matched


def resonance(bg,N):
    # Kerr linearization with w(0)=1; beta times x completes the system.
    # A zero beta gives the normalized regular homogeneous solution.
    x,F,T1,T2,H,H1,W,W1 = operators(N)
    g,q,qp = bg['G'](x),bg['Q'](x),bg['Q'].deriv()(x)
    operator = 10*(T1@(g[:,None]*W))+q[:,None]*W1+3*qp[:,None]*W
    M = np.vstack([np.column_stack([operator,10*np.ones_like(x),x]),
                   np.r_[W[N//2],0,0]])
    return np.linalg.solve(M,np.r_[np.zeros_like(x),1])[-1]
