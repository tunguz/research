"""Inverse boundary matching of a Gaussian-null collar to a biaxial AdS exterior."""
from pathlib import Path
import sys
import numpy as np
from scipy import linalg
from scipy.special import eval_legendre, eval_jacobi
from numpy.polynomial.legendre import leggauss

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'nonlinear'))
import axes, shoot, backgrounds
from match import Match, cut
from deturck import reference, metric
from solve import sample
from gram import normalized


def register(tau):
    """Register an n=1 even profile in the in-memory dictionaries of the collar code."""
    tau = float(tau)
    if tau in shoot.CASES:
        return
    src = axes._source()
    if tau in src:
        for path in ('profiles.json', 'audit_profiles.json', 'fourier_profiles.json'):
            if src[tau][0] in (axes.SPECTRUM/path).read_text():
                shoot.CASES[tau] = src[tau][0], path
                return
    key = 'n1_finite_'+str(tau)
    name, row = backgrounds.generate((key, 1, str(tau), '0', 40))
    src[tau] = name, row
    shoot.CASES[tau] = name, ''
    loader = shoot.load
    def patched(k, path):
        if k == key:
            return {a: np.polynomial.Chebyshev(v) if a in ('G','B','P','Q') else v
                    for a,v in row.items()}
        return loader(k, path)
    shoot.load = patched


def angular(x, L):
    """(log B, log b, T/Omega-1, Hbar, V/Omega) harmonic amplitudes."""
    q = 1-x*x
    a = np.zeros((len(x), 5, 3+5*(L//2)), dtype=x.dtype)
    a[:, :3, :3] = np.eye(3)
    for j in range(2,L+1,2):
        i = 3+5*(j//2-1)
        a[:, :3, i:i+3] = eval_legendre(j,x)[:, None, None]*np.eye(3)
        a[:, 3:, i+3:i+5] = (eval_jacobi(j-1,1,1,x)*(j+1)/2)[:, None, None]*np.eye(2)
    return a


def end(x, par):
    j,b,t,h,v = np.einsum('mij,j->im',angular(x, 2*((len(par)-3)//5)),par)
    z = 0*x
    return np.stack([z,j,z,z,b,z,h,t-(x/2+(1-x*x)*h)*v,v],axis=1)


def linear_guess(tau,L):
    s = 1.4
    c = 1+3*s
    B = -3*c*(4*s*s+5*s+2)/(4*s*(s+1))
    K = 3*c*(3*s+2)*(19*s+10)/(4*s*(s+1)*(5*s+2))
    C = 9*c*(2*s+1)*(3*s+2)*(5*s+6)/(16*s*(s+1)*(5*s+2)*(5*s+3))
    A = 9*c*s*(2*s+1)*(3*s+2)/(8*(5*s+3))
    e = 2*s**3*(s+1)**2*(2*s+1)
    O = np.sqrt((1+2*s)/(2*s))
    p = np.zeros(3+5*(L//2))
    p[8:13] = np.array([B+K,2*B,3*c,-C,4*A/np.sqrt(e)/O])*tau/105
    return p


class Driven(Match):
    def __init__(self,tau,n,m,zc=.5,L=8,N=38,s=None,power=1):
        register(tau)
        super().__init__(tau,n,m,-np.log(zc),N=N,s=s)
        from stretch import remesh
        remesh(self,power)
        self.L = L
        self.inner_ref = self.initial.copy()
        self.rf = ((self.z-self.z[0])/(1-self.z[0]))[:,None,None]**3
        self.index = np.flatnonzero(self.active)
        self.quad,self.wt = leggauss(2*m+4)
        self.inner_cut = cut(*self.inside(self.quad))
        self.proj = self.project()

    def project(self):
        # Orthonormal scalar, spin-one and spin-two harmonic projections of K.
        u,w = self.quad,self.wt
        q = 1-u*u
        tests=[]
        for j in range(0,self.L+1,2):
            row = [eval_legendre(j,u)]*4
            if j:
                row += [np.sqrt(q)*eval_jacobi(j-1,1,1,u)]*2
                row += [q*eval_jacobi(j-2,2,2,u)]
            for k,b in enumerate(row):
                v=np.zeros((len(u),7))
                v[:,k]=w*b/np.sqrt((w*b*b).sum())
                tests.append(v)
        return np.array(tests)

    def curvature(self,y):
        gi,_,ki,li = self.inner_cut
        G,h = self.outside(y,self.z[:1],self.quad)
        _,_,ko,lo = cut(G,h,0*self.quad,0*self.quad)
        identity = np.broadcast_to(np.eye(2),(len(self.quad),2,2))
        k = normalized(gi,identity,ko-ki,identity*0)[0]
        h = lo-li
        return np.stack([k[:,0,0],k[:,1,1],k[:,0,1],(h+k[:,2,2])*.5,
                         k[:,0,2],k[:,1,2],(h-k[:,2,2])*.5],axis=1)

    def constraints(self,y):
        return np.einsum('ijk,jk->i',self.proj,self.curvature(y))

    def apply(self,y,p):
        y[-1] = end(self.u,p)
        self.initial = self.inner_ref + self.rf*y[-1]
        self.ref = reference(self.s,self.zz,self.uu,self.jet(self.initial))

    def start(self,p=None):
        p = linear_guess(self.tau,self.L) if p is None else p.copy()
        self.apply(self.inner_ref.copy(),p)
        return self.initial.copy(),p

    def direction(self,y,p,cutoff):
        self.apply(y,p)
        f = self.jet(y)
        r,I = self.operator(f)
        J = self.jac(f,I)
        rhs = np.empty((len(self.index),len(p)+1))
        rhs[:,0] = r.ravel()[self.index]
        step = 1e-23
        for i in range(len(p)):
            yp = y.astype(complex)
            pp = p.astype(complex)
            pp[i] += 1j*step
            self.apply(yp,pp)
            rhs[:,i+1] = self.operator(self.jet(yp))[0].ravel()[self.index].imag/step
        self.apply(y,p)
        sol = linalg.solve(J,rhs,overwrite_a=True,check_finite=False)
        c = self.constraints(y)
        dc = np.empty((len(c),len(p)+1))
        for i in range(len(p)+1):
            v = y.astype(complex)
            v[self.part][self.active] -= 1j*step*sol[:,i]
            if i:
                pp=p.astype(complex)
                pp[i-1]+=1j*step
                v[-1] = end(self.u,pp)
            dc[:,i] = self.constraints(v).imag/step
        dp,_,rank,sv = linalg.lstsq(dc[:,1:],-c-dc[:,0],cond=cutoff)
        dy = np.zeros_like(y)
        dy[self.part][self.active]= -sol[:,0] - np.einsum('ij,j->i',sol[:,1:],dp)
        return dy,dp,sv

    def fit(self,state=None,maxit=8,cutoff=1e-9,verbose=True):
        y,p = self.start() if state is None else state
        if state is None:
            self.apply(y,p)
            y=self.solve(y,tol=1e-8)
        for it in range(maxit+1):
            self.apply(y,p)
            r = abs(self.operator(self.jet(y))[0]).max()
            c = abs(self.constraints(y)).max()
            if verbose:
                print(it,'bulk %.2e interface %.2e correction' % (r,c),flush=True,end=' ')
            if it==maxit:
                if verbose: print()
                if r>1e-8 or c>2e-7:
                    raise RuntimeError(('fit did not converge',r,c))
                break
            dy,dp,sv = self.direction(y,p,cutoff)
            if verbose:
                print('%.3g sv %.3g %.3g' % (max(abs(dp)),sv[0],sv[-1]),flush=True)
            if max(abs(dp))>1. or np.max(abs(dy))>1:
                raise RuntimeError("large correction")
            if max(abs(dp))<1e-8 and r<1e-8 and c<2e-7:
                break
            p+=dp
            y+=dy
        return y,p

    def save(self,name,y,p):
        self.apply(y,p)
        np.savez_compressed(HERE/name,z=self.z,u=self.u,s=self.s,y=y,initial=self.initial,
                            tau=self.tau,depth=self.depth,N=self.N,clock=self.factor,power=self.power,par=p)


if __name__=='__main__':
    import time
    tau,n,m,z,L,N=map(float,sys.argv[1:7])
    w = Driven(tau,int(n),int(m),z,int(L),int(N),power=int(sys.argv[7]) if len(sys.argv)>7 else 1)
    start=time.time()
    y,p=w.fit(w.start() if "--cold" in sys.argv else None)
    print('seconds',time.time()-start,'s',w.s)
    print(p)
    print(w.stats(y))
    w.save(sys.argv[8] if len(sys.argv)>8 else 'trial.npz',y,p)
