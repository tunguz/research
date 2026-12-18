"""Floating-point helpers for the collar program (exploration only; nothing here is certified)."""
import numpy as np
from scipy.integrate import solve_ivp

def constants(K):
    lo,hi=1/3,0.5
    for i in range(200):
        m=(lo+hi)/2
        if 8*m**3*(1-m)**2*(1-2*m)>K: lo=m
        else: hi=m
    m=(lo+hi)/2; gam=np.sqrt(3*m-1); om=0.5*np.sqrt(25-35*m)
    return m,gam,om

def eigbasis(K):
    """Columns of P: e_l (gamma), e_x (-2gamma), e_xi1, e_xi2 (focus, real form), e_w (0).
    Deviation coordinates z=(rho,g,a,u,v)=X-E+. Coordinates c = Pinv z = (l, x, xi1, xi2, w)."""
    m,gam,om=constants(K)
    M=np.array([[-2*gam,6,0,0,0],[0,0,1,0,0],[0,0,gam,1,0],[0,0,0,2*gam,-m],[0,0,0,10,-3*gam]],float)
    el=np.array([2/gam**2,1/gam,1,0,0.])
    ex=np.array([1,0,0,0,0.])
    ew=np.array([3/gam,1,0,0,0.])
    N0=M[3:,3:]
    lam,V=np.linalg.eig(N0); i=np.argmax(lam.imag); vv=V[:,i]/V[0,i]
    S=np.column_stack([vv.real,-vv.imag])   # S^-1 N0 S = -gam/2 I + om J
    # full focus eigenvectors: solve (M - lambda) e = 0 with (u,v) part given, complex
    lamc=-gam/2+1j*om
    e=np.zeros(5,complex); e[3:]=vv
    # rows rho,g,a: (-2g-l)er+6eg=0; -l eg+ea=0; (g-l)ea+eu=0
    e[2]=-e[3]/(gam-lamc); e[1]=e[2]/lamc; e[0]=6*e[1]/(2*gam+lamc)
    exi1=e.real; exi2=-e.imag
    P=np.column_stack([el,ex,exi1,exi2,ew])
    return M,P,np.linalg.inv(P),S,(m,gam,om)

def rhs(X):
    r,G,A,u,v=X
    return np.array([6*G-2-r*r/2, A, r*A/2+u, r*u-G*v, 10*u-1.5*r*v])

def Kof(X):
    r,G,A,u,v=X
    return (-4*A**4 + 8*A**3*G*r - 4*A**3*r + A**3*v - 16*A**2*G**3 - 4*A**2*G**2*r**2 + 20*A**2*G**2 + 4*A**2*G*r**2 + 6*A**2*G*u - 8*A**2*G - 2*A**2*r**2*u + 4*A**2*u + 16*A*G**4*r - 28*A*G**3*r + 2*A*G**3*v - A*G**2*r**2*v - 6*A*G**2*r*u + 12*A*G**2*r + 2*A*G**2*v + 2*A*G*r**3*u - 4*A*G*r*u - 3*A*G*u*v + 3*A*r*u**2 - 16*G**6 + 40*G**5 + 2*G**4*r*v + 12*G**4*u - 32*G**4 - 4*G**3*r**2*u - 2*G**3*r*v - 16*G**3*u - G**3*v**2 + 8*G**3 + 4*G**2*r**2*u + 3*G**2*r*u*v + 4*G**2*u - 2*G*r**2*u**2 - 2*G*u**2 - u**3)

def germ(g,p,K,x0=1e-4,NG=40):
    """Axis germ (port of exp1_shoot.cpp germ): state X at x0 and s0."""
    Q=np.zeros(NG+6); Gc=np.zeros(NG+6); W=np.zeros(NG+6)
    a0=p-2*g*(1-g); d0=K/(2*g*p)-2*(1-g)*(p-g)
    Q[1]=1; Gc[0]=g; Gc[1]=a0; Gc[2]=d0/2; Q[2]=(6*g-2)/2; Q[3]=6*Gc[1]/6
    for k in range(NG):
        s=10*(k+2)*(k+1)*Gc[k+2]
        for i in range(2,k+1): s+=Q[i]*(k-i+1)*W[k-i+1]
        for i in range(1,k+1): s+=3*(i+1)*Q[i+1]*W[k-i]
        W[k]=-s/(k+3)
        gw=sum(Gc[i]*W[k-i] for i in range(k+1))
        Gc[k+3]=gw/((k+1)*(k+2)*(k+3))
        Q[k+4]=6*Gc[k+2]/((k+4)*(k+3))
    pv=lambda c,x: np.polyval(c[::-1],x)
    q0=pv(Q,x0); q1=pv(np.arange(len(Q))*Q,x0)/x0 if False else sum(k*Q[k]*x0**(k-1) for k in range(1,len(Q)))
    g0=pv(Gc,x0); g1=sum(k*Gc[k]*x0**(k-1) for k in range(1,len(Gc))); g2=sum(k*(k-1)*Gc[k]*x0**(k-2) for k in range(2,len(Gc)))
    w0=pv(W[:NG],x0)
    q=np.sqrt(q0)
    return np.array([q1/q,g0,q*g1,q0*g2,-q0*q*w0]), d0

def shoot(X0,T,events=None,rtol=1e-13,atol=1e-15,dense=True):
    return solve_ivp(lambda t,y: rhs(y),(0,T),X0,method='DOP853',rtol=rtol,atol=atol,dense_output=dense,events=events)
