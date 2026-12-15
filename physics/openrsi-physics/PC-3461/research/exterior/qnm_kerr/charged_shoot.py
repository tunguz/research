"""Independent static shooting at extremality, k = omega-2K Omega_H."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root


def mismatch(k,s,K,scale,R=400.,outer=1.e5,join=1.,tol=5.e-12,angle=0.):
    """Normalized two-sided Wronskian for the static radial equation."""
    A=1+3*s
    wh=2*K*np.sqrt(1+.5/s)
    d=s*s*(1+2*s)
    alpha=np.sqrt(s*(s*s+d))/(2*A)
    beta=K*np.sqrt((1+2*s)/(1+s))/A
    G1=(3*s*s+d)/(4*A*A)-2*alpha**2/A
    rho=1j*(beta+k*G1/(2*alpha))
    # Integrate u=sqrt(y) Phi, y=x-s, with respect to log y.
    def rhs(t,U):
        y=np.exp(t)
        x=y+s
        a=y+A
        P=y/a
        H=wh*x*(x+s)/(2*a*a)
        G=x*(x*x+d)/(4*a*a)
        V=K/a+K*K*x/(2*s*a*a)-.25-.5*P+(k/y)*(H+k/y*G)
        return [U[1],-P*U[1]-V*U[0]]
    def march(y,dy):
        a=np.log(y)
        b=np.log(join*np.sqrt(scale))-a
        z=solve_ivp(lambda t,U:b*np.asarray(rhs(a+b*t,U)),[0.,1.],[1.+0j,dy],
                    method='DOP853',rtol=tol,atol=tol)
        assert z.success
        return z.y[:,-1]/np.linalg.norm(z.y[:,-1])
    start=scale/R*np.exp(1j*angle)
    a=march(start,.5-1j*alpha*k/start-rho)
    # Remove the rapidly rotating arbitrary normalization from the cutoff.
    phase=1j*alpha*k/start+rho*np.log(scale/start)+.5*np.log(start)
    a*=np.exp(1j*phase.imag)
    b=march(outer,-1.5)
    return a[0]*b[1]-a[1]*b[0]


def refine(guess,s,K,**kw):
    # Scale by the detuning to avoid loss of relative precision near threshold.
    scale=abs(guess)
    def f(uv):
        z=mismatch(complex(*uv)*scale,s,K,scale,**kw)
        return [z.real,z.imag]
    z=root(f,[guess.real/scale,guess.imag/scale],tol=2.e-11)
    return complex(*z.x)*scale,np.linalg.norm(z.fun)


if __name__=='__main__':
    from charged_tower import asymptotics
    s,K=1.4,4
    val,q=asymptotics(s,K)
    for n in range(1,9):
        guess=val*q**n
        if n==1:
            guess=-.2325+.01827j
        k,e=refine(guess,s,K)
        print(n,k,e,abs(k/(val*q**n)-1),flush=True)
