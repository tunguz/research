"""Complex determinant of the full symmetry-preserving tensor pencil.

Perform block Gaussian elimination of each spectral panel and then
eliminate the interface values from the tridiagonal Schur complement.
"""
from pathlib import Path
import sys
import numpy as np
from scipy import linalg
from scipy.linalg.blas import zgemm
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'qnm'))
from panels import Background, Multi, Grid


def partition(level=5,n=9,ratio=4.):
    z=[0.]+[.16*ratio**(-k) for k in range(level,-1,-1)]+[.37,.66,.86,1.]
    g=Grid(z,[n]*(level+1)+[n+1]*3+[n+3])
    g.z=g.z.real
    return g


def amplitudes(labels,z):
    # Conjugate covariant components in the coframe. Rescaling within
    # each panel is held constant. All such factors cancel in ratios.
    b=.23/max(z,.00000000000001)
    f=np.array([b,.25/b,1.,1.,1.])
    return np.array([f[i]*f[j] for _,_,(i,j) in labels])


class Blocks:
    def __init__(self,p):
        self.p=p
        self.d=d=p.d
        self.data=[]
        g=p.grid
        for k,part in enumerate(g.sections):
            size=g.counts[k]
            left,right=int(k>0),int(k+1<len(g.sections))
            reg=np.arange(left,size-right)
            ends=np.array(([0] if left else [])+([size-1] if right else []))
            D,DD=g.D[k]
            h=(g.points[k+1]-g.points[k]).real
            z=g.points[k+1].real
            F=amplitudes(p.labels,z)
            C=F[None,:,None]/F[None,None,:]
            G,J,K,T,V=[v[part][reg]*C for v in p.ops]
            def assemble(idx):
                Id=np.eye(size)[np.ix_(reg,idx)][:,None,:,None]
                first=D[np.ix_(reg,idx)][:,None,:,None]
                second=DD[np.ix_(reg,idx)][:,None,:,None]
                y=G[:,:,None,:]*Id+J[:,:,None,:]*first+K[:,:,None,:]*second
                w=p.bg.clock*(T[:,:,None,:]*Id+V[:,:,None,:]*first)
                return [a.reshape(len(reg)*d,-1) for a in [y,w]]
            ai,bi=assemble(reg)
            ab,bb=assemble(ends)
            normal=D[ends].copy()*h
            if left: normal[0]*=-1
            M=np.kron(normal[:,ends],np.eye(d))
            self.data.append((ai,bi,ab,bb,M,normal[:,reg],F,h))

    def logdet(self,s):
        """Log determinant modulo 2 pi i, up to a frequency-independent factor."""
        s=complex(s)
        diag=[]
        swap=0
        def lu(m):
            nonlocal swap
            L,piv=linalg.lu_factor(np.asfortranarray(m),overwrite_a=True,check_finite=False)
            diag.append(np.diag(L))
            swap+=np.count_nonzero(piv!=np.arange(len(piv)))
            return L,piv
        d=self.d
        edge=None
        for j,(a,b,u,v,r,l,f,h) in enumerate(self.data):
            Y=linalg.lu_solve(lu(a+s*b),np.asfortranarray(u+s*v),overwrite_b=True,check_finite=False)
            R=r-np.einsum('ij,jkl->ikl',l,Y.reshape(len(l.T),d,-1)).reshape(len(r),-1)
            if j:
                c=f/prev
                R[:d,:d]+=edge*(c[:,None]/c[None,:])*(h/hp)
                factor=lu(R[:d,:d])
                if len(r)>d:
                    x=linalg.lu_solve(factor,R[:d,d:],check_finite=False)
                    edge=zgemm(-1.,R[d:,:d],x,1.,R[d:,d:])
            else:
                edge=R
            prev,hp=f,h
        vals=np.concatenate(diag)
        return np.sum(np.log(vals.astype(complex)))+1j*np.pi*(swap%2)

    def spectrum(self,shift=.7,qz=False):
        """Eliminate matching conditions, then solve the whole finite problem."""
        g=self.p.grid
        d=self.d
        n=g.n
        join=np.zeros((len(g.inter),n))
        for j,part in enumerate(g.sections):
            if j: join[j-1,part]-=g.D[j][0][0]
            if j+1<len(g.sections): join[j,part]+=g.D[j][0][-1]
        ir=np.setdiff1d(np.arange(n),g.inter)
        U=-linalg.solve(join[:,g.inter],join[:,ir])
        A,B=[np.zeros((len(ir)*d,)*2,dtype=self.p.ops[0].dtype) for _ in range(2)]
        h=0
        scales=[]
        for k,(a,b,u,v,_,l,f,_) in enumerate(self.data):
            n0=len(a)
            cols=slice(h,h+n0)
            for R,L,E in [(A,a,u),(B,b,v)]:
                R[cols,cols]=L
                V=E.reshape(n0,-1,d)
                W=U[max(0,k-1):k+1]
                R[cols]+=np.einsum('ijk,jl->ilk',V,W).reshape(n0,-1)
            scales.extend([f]*(n0//d))
            h+=n0
        # Rows are in local units. Adjust the trial coordinates in other panels.
        scales=np.concatenate(scales)
        for M in [A,B]:
            row=0
            for a,_,_,_,_,_,f,h in self.data:
                M[row:row+len(a)]*=np.tile(f,len(ir))[None,:]/scales[None,:]
                row+=len(a)
        if qz:
            C=shift*B
            for iteration in range(6):
                row=np.sqrt(np.maximum(np.max(abs(A),axis=1),np.max(abs(C),axis=1)))
                A/=row[:,None]
                C/=row[:,None]
                col=np.sqrt(np.maximum(np.max(abs(A),axis=0),np.max(abs(C),axis=0)))
                A/=col[None,:]
                C/=col[None,:]
            v=linalg.eigvals(-A,C,check_finite=False)
            return shift*v[np.isfinite(v)]
        X=linalg.solve(A+shift*B,B,overwrite_a=True,overwrite_b=True,check_finite=False)
        return shift-1/linalg.eigvals(X,overwrite_a=True,check_finite=False)
