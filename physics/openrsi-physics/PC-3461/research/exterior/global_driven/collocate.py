"""Compact radial method of lines. Exploratory, Einstein units Ric=-g."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import roots_legendre, eval_legendre

HERE=Path(__file__).resolve().parent
_CACHE=TemporaryDirectory()
CACHE=Path(_CACHE.name)
sys.path.insert(0,str(HERE.parent/"nonlinear"))
import shoot as sh
import axes
import backgrounds as bg


def prepare(tau):
    if tau in sh.CASES:
        return
    row = axes._source().get(tau)
    if row is None:
        p=HERE/('horizon_%s.json'%tau)
        if not p.exists():
            p=CACHE/p.name
        if not p.exists():
            k,f = bg.generate(('n1_'+str(tau),1,str(tau),'0',44))
            bg.save({k:f},p)
        import json
        k,f=next(iter(json.loads(p.read_text()).items()))
        axes._source()[tau]=(k,f)
        sh.CASES[tau]=(k,p)
    else:
        name, f=row
        for path in ('profiles.json','audit_profiles.json','fourier_profiles.json'):
            if name in (sh.SPECTRUM/path).read_text():
                sh.CASES[tau]=(name,path)
                break


class Angular:
    def __init__(self,tau,n,nq=None,coordinates=None):
        self.tau=tau
        self.n=n
        if coordinates is None:
            self.x, self.w=roots_legendre(nq or (2*n+9))
        else:
            self.x,self.w=coordinates,np.zeros_like(coordinates)
        self.b=sh.basis(self.x,n)
        self.test=[(b[:,0,:]*self.w[:,None]).T for b in self.b]
        self.splits=np.cumsum([b.shape[2] for b in self.b])[:-1]
        self.frame,self.bg=sh.horizon(tau,self.x)

    def syn(self,v):
        return sh.synthesize(np.split(v,self.splits),self.b)

    def proj(self,y):
        # Some Accelerate builds set spurious floating flags on small matvecs.
        with np.errstate(all='ignore'):
            out=np.concatenate([a @ col for a,col in zip(self.test,y.T)])
        if not np.isfinite(out).all():
            raise ArithmeticError('nonfinite angular projection')
        return out

    def metric(self,z,y,v,acc=None):
        # dy/dlog rho = v. Powers of rho and 1-z are factored out.
        g,dg,ddg=sh.metric(self.frame,self.bg+self.syn(y),0)
        h,dh,_=sh.metric(self.frame,self.syn(v),1)
        P=sh.POW+z*sh.W
        dg[0]=P*g+h
        dg[1]*=1-z
        ddg[0,0]=(P*(P-1)+z*(1-z)*sh.W)*g+(2*P-1)*h
        if acc is not None:
            ddg[0,0]+=np.einsum('xk,kij->xij',self.syn(acc)[:,0],sh.E)
        ddg[1,1]*=(1-z)**2
        ddg[1,0]=ddg[0,1]=P*dg[1]+(1-z)*dh[1]
        return g,dg,ddg

    def accelerations(self,z,y,v):
        g,dg,ddg=self.metric(z,y,v)
        I=np.linalg.inv(g)
        R,_=sh.einstein(I,[],(g,dg,ddg))
        # Enforce E_rhorho and TF E_AB, then E_rhoA and E_rhov.
        a=np.zeros_like(g)
        q=I[:,2:,2:]
        U=2*R[:,2:,2:]/I[:,1,1,None,None]
        fix=(2*R[:,1,1]-np.einsum('xij,xij->x',q,U))/np.trace(q,axis1=1,axis2=2)
        a[:,2:,2:]=U+fix[:,None,None]*np.eye(3)
        a[:,0,2:]=a[:,2:,0]=-2*R[:,1,2:]-np.einsum('xi,xij->xj',I[:,1,2:],a[:,2:,2:])
        a[:,0,0]=-2*R[:,1,0]-np.einsum('xi,xi->x',I[:,1,2:],a[:,2:,0])
        out=np.einsum('xij,kij->xk',a,sh.E)
        out[:,1:4]*=0.5
        return self.proj(out)

    def rhs(self,l,Y):
        y,v=Y.reshape(2,-1)
        z=1/(1+np.exp(-l))
        return np.concatenate([v,self.accelerations(z,y,v)])

    def residual(self,l,Y):
        y,v=Y.reshape(2,-1)
        z=1/(1+np.exp(-l))
        a=self.accelerations(z,y,v)
        vals=self.metric(z,y,v,a)
        g=vals[0]
        R,_=sh.einstein(np.linalg.inv(g),[],vals)
        e=np.max(abs(R))
        return [e,np.max(abs(sh.equations(R))),np.min(np.linalg.eigvalsh(g[:,2:,2:])),np.min(np.linalg.inv(g)[:,1,1])]


def integrate(tau=.25,n=12,n0=32,N=28,a=1.25,rho=0.85,stop=10,tol=3e-11,trace=False):
    prepare(tau)
    inner=sh.Recurrence(tau,n0,scale=a).extend(N)
    m=Angular(tau,n)
    z=rho/(rho+a)
    vec=np.array([np.concatenate([c[:b.shape[-1]] for c,b in zip(row,m.b)]) for row in inner.coeff])
    js=np.arange(1,N+1)
    y0=np.einsum("j,jx->x",z**js,vec)
    v0=np.einsum("j,jx->x",js*(1-z)*z**js,vec)
    Y=np.concatenate([y0,v0])
    l0=np.log(rho/a)
    if trace:
        print('initial',m.residual(l0,Y),flush=True)
    sol=solve_ivp(m.rhs,[l0,stop],Y,dense_output=True,method='DOP853',rtol=tol,atol=.01*tol)
    if trace:
        print(sol.success,sol.nfev,flush=True)
        for l in np.linspace(l0,sol.t[-1],13):
            print(round(l,2),'%.3g'%(a*np.exp(l)),*['%.5g'%x for x in m.residual(l,sol.sol(l))],flush=True)
    return sol,m

if __name__=='__main__':
    for tau in (0,0.1,0.25):
        print('tau',tau,flush=True)
        integrate(tau=tau,trace=True)
