"""No reflection symmetry. Both primitive axis vectors are included."""
from pathlib import Path
from functools import lru_cache
from unittest.mock import patch
import numpy as np
from scipy.special import roots_legendre,eval_legendre,eval_jacobi,poch
from scipy.integrate import solve_ivp
from collocate import Angular,sh,bg,HERE,CACHE
from shoot_wall import quotient
import gram


def complete(x,n):
    """Regular tensor basis with both parities, including spin-one j=1."""
    f=1-x*x
    bases=[]
    for s in range(3):
        ls=-s*x/f
        dl=-s*(1+x*x)/f**2
        b=[]
        for j in range(s,n+1):
            a,d,dd=[eval_jacobi(j-k,k,k,x)*poch(j+1,k)/2**k if j>=k
                    else np.zeros_like(x) for k in range(s,s+3)]
            norm=f**(s/2)/np.sqrt(2*poch(j-s+1,2*s)/(2*j+1))
            b.append(norm*np.stack([a,d+ls*a,dd+2*ls*d+(ls**2+dl)*a]))
        bases.append(np.stack(b,axis=-1).transpose(1,0,2))
    return [bases[s] for s in sh.SPIN]


@lru_cache(None)
def prepare0(tau,tilt):
    name='n0_tau%s_tilt%s'%(tau,tilt)
    path=HERE/(name+'.json')
    if not path.exists():
        path=CACHE/path.name
    if not path.exists():
        _,data=bg.generate((name,0,str(tau),str(tilt),40))
        bg.save({name:data},path)
    key=(0,tau,tilt)
    sh.CASES[key]=(name,path)
    return key,bg.load(name,path)


def frame0(profile,x):
    G,B,P,K=(profile[v] for v in ('G','B','P','K'))
    integral=G.integ(lbnd=0)
    def omega(z):
        Q=(1-z*z)*B(z)
        Qp=-2*z*B(z)+(1-z*z)*B.deriv()(z)
        return (2*integral(z)-Qp+Q*(G.deriv()(z)/G(z)+P.deriv()(z)/P(z)))/np.sqrt(K)
    u=np.sqrt((1-x*x)*B(x)/G(x))
    p=np.sqrt(P(x))
    lam=lambda z:G(z)*np.sqrt(P(z))/B(z)
    L,R=lam(-1.),lam(1.)
    A=np.zeros((len(x),5,5))
    A[:,0,0]=4
    A[:,1,1]=1
    A[:,2,2]=1/u
    A[:,3,3]=u/p*(L-R)
    A[:,3,4]=u/p*(L+R)/2
    v=L*(omega(x)-omega(-1.))
    w=R*(omega(x)-omega(1.))
    A[:,4,3]=p*(v-w)
    A[:,4,4]=p*(v+w)/2
    return A


class Tilted:
    def __init__(self,tau=.05,tilt=.04,n=12,n0=20,N=36,a=1.25,rho=1.,end=8192.,tol=4e-12):
        self.key,self.bg=prepare0(tau,tilt)
        self.tau,self.tilt=tau,tilt
        self.n,self.n0,self.N=n,n0,N
        self.a,self.start,self.end=a,rho,end
        with patch.object(sh,'basis',complete):
            inner=sh.Recurrence(self.key,n0,scale=a).extend(N)
            self.m=Angular(self.key,n)
        self.coeff=inner.coeff
        z=rho/(rho+a)
        vec=np.array([np.concatenate([c[:b.shape[-1]] for c,b in zip(row,self.m.b)]) for row in inner.coeff])
        js=np.arange(1,N+1)
        Y=np.einsum('ij,jk->ik',np.stack([z**js,js*(1-z)*z**js]),vec).ravel()
        self.sol=solve_ivp(self.m.rhs,[np.log(rho/a),np.log(end/a)],Y,dense_output=True,
                           method='DOP853',rtol=tol,atol=tol*.01)
        if not self.sol.success:
            raise RuntimeError(self.sol.message)

    def metric(self,rho,x,raw=False):
        x=np.atleast_1d(x)
        n=self.n if rho>=self.start else self.n0
        with patch.object(sh,'basis',complete):
            pt=Angular(self.key,n,coordinates=x)
        z=rho/(rho+self.a)
        if rho>=self.start and hasattr(self,"archived"):
            y,v,acc=self.archived(rho)
        elif rho>=self.start:
            y,v=self.sol.sol(np.log(rho/self.a)).reshape(2,-1)
            acc=self.m.accelerations(z,y,v)
        else:
            js=np.arange(1,self.N+1)
            vec=np.array([np.concatenate(row) for row in self.coeff])
            y,v,acc=np.einsum('ij,jk->ik',np.stack([z**js,js*(1-z)*z**js,
                         js*(1-z)*z**js*(js*(1-z)-z)]),vec)
        g,dg,ddg=pt.metric(z,y,v,acc)
        if raw:
            return g,dg,ddg
        A=frame0(self.bg,x)
        A[:,0]*=rho
        A[:,1]/=rho
        A[:,2:]/=1-z
        factors=np.stack([np.full_like(x,1/rho),1/(pt.frame[0]*(1-z))])
        def convert(X):
            return A.transpose(0,2,1) @ X @ A/4
        dG=convert(dg)*factors[...,None,None]
        ddG=convert(ddg)*(factors[None]*factors[:,None])[...,None,None]
        return convert(g),dG.swapaxes(0,1),np.moveaxis(ddG,2,0)

    def source(self,rho=None,nq=68):
        x,w=roots_legendre(nq)
        if rho is None:
            rho=self.end
        (G,dG,_),(h,_,_)=quotient(*self.metric(rho,x))
        b=G[:,1,1]
        U=2*G[:,1,2]/b
        dU=(2*dG[:,1,1,2]-U*dG[:,1,1,1])/b
        assert np.min(dU)>0
        angular=G[:,1:,1:]
        shifts=np.linalg.solve(angular,G[:,1:,:1])[:,:,0]
        lapse=np.sqrt((np.einsum('xa,xa->x',shifts,G[:,0,1:])-G[:,0,0])/b)
        E=4*h[:,1,1]*(1-U*U)/(b*dU**2)
        F=4*(G[:,2,2]/b-U**2/4)/(1-U*U)
        weights=w*dU/2
        T=weights@lapse
        q=G[:,0,1]/b
        omega=weights@q
        angular_tilt=6*np.dot(weights,q*U)
        q=(q-omega-angular_tilt*U/2)/T
        V=(shifts[:,1]-angular_tilt)/T
        return dict(mu=x,U=U,dU=dU,weights=weights,T=T,omega=omega,tilt=angular_tilt,
                    q=q,V=V,N=lapse/T,E=E,F=F)

    def moments(self,rho=None,nq=68,jmax=12):
        d=self.source(rho,nq)
        return {k:np.array([(2*j+1)*np.dot(d['weights']*d[k],eval_legendre(j,d['U']))
                            for j in range(jmax+1)]) for k in ['q','N','E','F','V']}


if __name__=='__main__':
    for tau in (.05,.1):
        g=Tilted(tau)
        for r in [1.,4.,16.,64.,256.,1024.,8192.]:
            x,w=roots_legendre(40)
            G,H=quotient(*g.metric(r,x))
            error=max(np.max(abs(v)) for v in gram.normalized(G[0],H[0],*gram.einstein(*G,*H)))
            print(tau,r,'%.4g'%error,*['%.7g'%v for v in g.moments(r)['q'][2:7]],flush=True)
