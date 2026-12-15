"""Physical metric jets for the radial-constraint solution in the GNC chart."""
import numpy as np
from scipy.special import roots_legendre,eval_legendre
from collocate import Angular,integrate,axes,sh
from shoot_wall import wall,quotient


class Exterior:
    """Stationary solution in the ingoing (v,rho,mu,psi,phi) chart, Ric=-4g.

    rho is the trace-normalized affine radius. mu uses the normalized horizon
    volume label propagated along null geodesics.  Numerical errors, including
    the switch in angular cutoff, are quantified separately.
    """

    def __init__(self,tau=.25,n=16,n0=32,N=36,a=1.25,rho=1.,end=16384.,tol=4e-12):
        self.tau=tau
        self.n,self.n0,self.N=n,n0,N
        self.a,self.start,self.end=a,rho,end
        self.sol,self.m=integrate(tau,n,n0,N,a,rho,np.log(end/a),tol)
        if not self.sol.success:
            raise RuntimeError(self.sol.message)

    def inner(self,rho,x):
        return wall(self.tau,x,rho,self.n0,self.N,self.a)

    def outer(self,rho,x,raw=False):
        """Return (g,dg,ddg) for scalar rho and 1D x. Derivatives in (rho,mu)."""
        x=np.atleast_1d(np.asarray(x,dtype=float))
        if rho < self.start or rho > self.end or np.max(abs(x))>=1:
            raise ValueError("Use principal orbits and a radial point in range")
        l=np.log(rho/self.a)
        z=rho/(rho+self.a)
        y,v=self.sol.sol(l).reshape(2,-1)
        acc=self.m.accelerations(z,y,v)
        # Synthesize at requested coordinates, independent of the quadrature mesh.
        pt=Angular(self.tau,self.n,coordinates=x)
        g,dg,ddg=pt.metric(z,y,v,acc)
        if raw:
            return g,dg,ddg
        u=pt.frame[0]
        h=axes.horizon(self.tau,x)
        ell,D,p=h['ell'],h['D'],np.sqrt(h['P'])
        A=np.zeros_like(g)
        A[:,0,0]=4*rho
        A[:,1,1]=1/rho
        A[:,2,2]=1/u
        A[:,3,4]=ell*u/p
        A[:,4,3]=ell*D*p
        A[:,4,4]=ell*D*p*h['C']
        A[:,2:]/=1-z
        factors=np.stack([np.full_like(x,1/rho),1/(u*(1-z))])
        def convert(X):
            return A.transpose(0,2,1) @ X @ A/4
        dG=convert(dg)*factors[...,None,None]
        ddG=convert(ddg)*(factors[None]*factors[:,None])[...,None,None]
        return convert(g), dG.swapaxes(0,1), np.moveaxis(ddG,2,0)

    def metric(self,rho,x):
        return self.inner(rho,x) if rho<self.start else self.outer(rho,x)

    def source(self,rho=None,nq=83):
        """Return invariant functions on a constant-rho cut, normalized by mean lapse."""
        if rho is None:
            rho=self.end
        x,w=roots_legendre(nq)
        (G,dG,_),(h,_,_)=quotient(*self.metric(rho,x))
        b=G[:,1,1]
        U=2*G[:,1,2]/b
        dU=(2*dG[:,1,1,2]-U*dG[:,1,1,1])/b
        if np.min(dU)<=0:
            raise ValueError("Hopf latitude is not monotone")
        angular=G[:,1:,1:]
        shifts=np.linalg.solve(angular,G[:,1:,:1])[:,:,0]
        lapse=np.sqrt((np.einsum('xa,xa->x',shifts,G[:,0,1:])-G[:,0,0])/b)
        E=4*h[:,1,1]*(1-U*U)/(b*dU**2)
        F=4*(G[:,2,2]/b-U**2/4)/(1-U*U)
        weights=w*dU/2
        T=weights @ lapse
        V=shifts[:,1]/T
        q=G[:,0,1]/b
        omega=weights @ q
        q=(q-omega)/T
        return dict(mu=x,U=U,dU=dU,weights=weights,T=T,omega=omega,
                    q=q,V=V,N=lapse/T,E=E,F=F)

    def moments(self,rho=None,nq=83,jmax=16):
        data=self.source(rho,nq)
        return {k:np.array([(2*j+1)*np.dot(data['weights']*data[k],eval_legendre(j,data['U']))
                            for j in range(jmax+1)]) for k in ['q','V','N','E','F']}
