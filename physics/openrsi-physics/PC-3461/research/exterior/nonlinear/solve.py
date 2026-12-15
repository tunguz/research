"""Newton collocation for two-ended, stationary rotating Einstein metrics."""
import numpy as np
from numpy.polynomial import chebyshev as ch
from scipy import linalg
from deturck import inner, metric, reference, residual, size, PARITY
from gram import einstein, normalized


def basis(t,n,parity=None,span=1):
    k = np.arange(n) if parity is None else 2*np.arange(n)+int(parity<0)
    eye = np.eye(k[-1]+1)
    B = ch.chebvander(t,k[-1])
    return np.stack([np.einsum('ij,jk->ik',B[:,:len(eye)-r],ch.chebder(eye,r,scl=span,axis=0)[:,k])
                     for r in range(3)])


def transform(z,u,rz,ru,p):
    # Return value and derivatives of interpolant in log(x-s), mu.
    def mix(a,b):
        return np.einsum('aij,jk->aik',a,linalg.inv(b))
    if z[0]>0:
        span = -2/np.log(z[0])
        A = mix(basis(1+span*np.log(rz),len(z),span=span),
                basis(1+span*np.log(z),len(z),span=span)[0])
        a = 1-rz
        A[2] = A[2]*a[:,None]**2-A[1]*(rz*a)[:,None]
    else:
        A = mix(basis(2*rz-1,len(z),span=2),basis(2*z-1,len(z),span=2)[0])
        a = rz*(1-rz)
        A[2] = A[2]*a[:,None]**2+A[1]*(a*(1-2*rz))[:,None]
    A[1] *= a[:,None]
    B = mix(basis(ru,len(u),p),basis(u,len(u),p)[0])
    return A,B


def sample(z,u,rz,ru,y):
    f = np.empty((len(rz),len(ru),6,9),dtype=y.dtype)
    for p in (1,-1):
        sel = np.nonzero(PARITY==p)[0]
        a,b = transform(z,u,rz,ru,p)
        for k,(i,j) in enumerate(((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))):
            f[:,:,k,:][:,:,sel] = np.einsum('ia,jb,abl->ijl',a[i],b[j],y[:,:,sel],optimize=False)
    return f.reshape(-1,6,9)


def mesh(z,u):
    return np.repeat(z,len(u)),np.tile(u,len(z))


class Problem:
    def __init__(self,tau,n,m,s=None,ref_power=3,depth=None,wall=True):
        self.tau = tau
        self.n,self.m = n,m
        self.s = size(tau) if s is None else s
        self.z = np.sin(np.pi*np.arange(n+1)/(2*n))**2
        if depth is not None:
            self.z = np.exp(-depth*(1-self.z))
        self.u = np.sin(np.pi*(np.arange(m)+.5)/(2*m))
        self.wall = wall and depth is not None
        self.i0 = 0 if self.wall else 1
        self.part = slice(self.i0,-1)
        self.active = np.ones((n-self.i0,m,9),bool)
        if self.wall:
            self.active[0,:,:] = False
            self.active[0,:,[0,2]] = True
        self.zz,self.uu = mesh(self.z[self.part],self.u)
        self.bc = inner(tau,self.u,self.s)
        self.initial = self.bc[None,:,:]*(1-self.z[:,None,None])**ref_power
        self.ref = reference(self.s,self.zz,self.uu,self.jet(self.initial))
        self.operators = {}
        for p in (1,-1):
            a,b = transform(self.z,self.u,self.z[self.part],self.u,p)
            a = a[:,:,self.part].copy()
            a[0] = np.eye(n-self.i0)
            b[0] = np.eye(m)
            self.operators[p] = np.stack([np.kron(a[i],b[j]) for i,j in
                                          [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]])
    def jet(self,y):
        return sample(self.z,self.u,self.z[self.part],self.u,y)

    def operator(self,f):
        r,I = residual(self.s,self.zz,self.uu,f,self.ref)
        if self.wall:
            ref = tuple(a[:self.m] for a in self.ref)
            _,xi,_,_ = residual(self.s,self.zz[:self.m],self.uu[:self.m],f[:self.m],ref,True)
            r[:self.m,:] = 0.
            r[:self.m,0] = xi[:,0]
            r[:self.m,2] = xi[:,1]
            I[:self.m] = 0.
        return r,I

    def jac(self,f,I):
        # Only three lower-order blocks are needed. The second derivative
        # coefficients of Ric - sym grad xi are scalar on metric variables.
        n = len(f)
        blocks = np.empty((3,n,9,9))
        g = f.astype(complex)
        for i in range(3):
            for j in range(9):
                g[:,i,j] += 1.e-24j
                blocks[i,:,:,j] = self.operator(g)[0].imag*1.e24
                g[:,i,j] -= 1.e-24j
        mat = np.zeros((n,9,n,9))
        for k,p in enumerate(PARITY):
            D = self.operators[p]
            mat[:,:,:,k] = np.einsum('ipa,ipb->pab',blocks[:,:,:,k],D[:3])
            mat[:,k,:,k] -= ((I[:,0,0,None]*D[3]+I[:,1,1,None]*D[5])*.5
                              +I[:,0,1,None]*D[4])
        x = mat.reshape(n*9,n*9)
        if self.wall:
            ix = np.flatnonzero(self.active)
            x = x[np.ix_(ix,ix)]
        return x

    def solve(self,y=None,verbose=False,maxit=10,tol=1e-8):
        y = self.initial.copy() if y is None else y.copy()
        for it in range(maxit+1):
            f = self.jet(y)
            R,I = self.operator(f)
            norm = np.linalg.norm(R)
            if verbose: print(it,norm,abs(R).max(),abs(y).max(),flush=True)
            if abs(R).max()<tol:
                return y
            if it==maxit:
                break
            J = self.jac(f,I)
            delta = np.zeros_like(y[self.part])
            delta[self.active] = linalg.solve(J,-R.ravel()[self.active.ravel()],overwrite_a=True)
            trial = y.copy()
            for k in range(10):
                trial[self.part] = y[self.part]+delta*2.**(-k)
                v = self.operator(self.jet(trial))[0]
                if np.linalg.norm(v)<norm:
                    y = trial
                    break
            else:
                raise RuntimeError(('line search',norm))
        raise RuntimeError(('no convergence',norm))

    def check(self,y,rz=None,ru=None):
        if rz is None: rz=self.z[self.part]
        if ru is None: ru=self.u
        z,u = mesh(rz,ru)
        f = sample(self.z,self.u,rz,ru,y)
        g,h,v = metric(self.s,z,u,f)
        ef,eb = einstein(*g,*h)
        nf,nb = normalized(g[0],h[0],ef,eb)
        error = np.maximum(abs(nf).max((1,2)),abs(nb).max((1,2)))
        ref = reference(self.s,z,u,sample(self.z,self.u,rz,ru,self.initial))
        out,xi,eh,eg = residual(self.s,z,u,f,ref,True)
        dg,dh = normalized(g[0],h[0],eg,eh)
        fixed = np.maximum(abs(dg).max((1,2)),abs(dh).max((1,2)))
        length = np.sqrt(np.einsum('pi,pij,pj->p',xi,h[0],xi))
        return np.stack([error,length,fixed]).reshape(3,len(rz),len(ru))
