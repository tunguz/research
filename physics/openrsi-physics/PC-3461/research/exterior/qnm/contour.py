"""Contour-deformed extremal pencil, C¹ matching to a real outer panel."""
from pencil import *
from scipy.linalg import block_diag


def path(t,k):
    return (t-1j*k*t*(1-t)**2, 1-1j*k*(1-t)*(1-3*t),1j*k*(4-6*t))


def cheb(n,t):
    base=ch.chebvander(2*t-1,n-1)
    inv=linalg.inv(base)
    def diff(k):
        return eins('ij,jk,kl->il',base[:,:n-k],ch.chebder(np.eye(n),k,scl=2,axis=0),inv)
    return diff(1),diff(2),inv


def mesh(ni,no,c,kappa):
    # Left closed at both ends. Right excludes the conformal boundary.
    pts=np.sin(np.pi*np.arange(ni)/(2*(ni-1)))**2
    u,du,ddu=path(pts,kappa)
    D,DD,V=cheb(ni,pts)
    z,d,dd,H=radial(no)
    y=np.r_[c*u,c+(1-c)*z]
    D=D/du[:,None]
    DD=(DD-ddu[:,None]*D)/du[:,None]**2
    return (y,block_diag(D/c,d/(1-c)),block_diag(DD/c**2,dd/(1-c)**2),
            block_diag(V,H),pts)


class Bent(Pencil):
    def __init__(self,bg,ni,no,degrees=(0,),c=.25,kappa=1.5,nq=None,trace_fix=0.):
        z,D,DD,inv,pts=mesh(ni,no,c,kappa)
        self.bg,self.degrees,self.n,self.z=bg,degrees,ni+no,z
        self.inv,self.pts,self.c,self.kappa,self.ni=inv,pts,c,kappa,ni
        self.nq=nq or max(10,2*max(degrees)+9)
        v,self.labels=radial_blocks(bg,z,degrees,self.nq,trace_fix)
        G,J,K,T,V=v
        d=self.d=len(self.labels)
        n=ni+no
        def assemble(*blocks):
            y=np.zeros((n,d,n,d),dtype=G.dtype)
            for M,R in zip(blocks,(np.eye(n),D,DD)):
                y+=eins('iab,ij->iajb',M,R)
            y[ni-1:ni+1]=0
            return y.reshape(n*d,n*d)
        self.A=assemble(G,J,K)
        self.B=assemble(T,V)*(-1j*bg.clock)
        self.A[(ni-1)*d:ni*d]=np.kron((np.eye(n)[ni-1]-np.eye(n)[ni]),np.eye(d))
        self.A[ni*d:(ni+1)*d]=np.kron((D[ni-1]-D[ni]),np.eye(d))

    def mode(self,om,vector):
        return Joined(self.bg,self.degrees,om,eins('ij,jk->ik',self.inv,vector.reshape(self.n,self.d)),
                      self.c,self.kappa,self.ni)


class Joined(Mode):
    def __init__(self,bg,degrees,om,coefs,c,kappa,ni):
        super().__init__(bg,degrees,om,coefs)
        self.join,self.kappa,self.ni=c,kappa,ni

    def radial_jet(self,z):
        out=np.zeros((3,len(z),self.c.shape[1]),complex)
        left=z.real<self.join
        for inner,ind,data in [(True,left,self.c[:self.ni]),(False,~left,self.c[self.ni:])]:
            if not np.any(ind): continue
            if inner:
                y=z[ind]/self.join
                t=y.real.astype(complex)
                for _ in range(12):
                    X,Xt,Xtt=path(t,self.kappa)
                    t-=(X-y)/Xt
                X,Xt,Xtt=path(t,self.kappa)
                assert max(abs(X-y))<1.e-8
                dz,d2z=self.join*Xt,self.join*Xtt
            else:
                t=(z[ind]-self.join)/(1-self.join)
                dz=np.full(len(t),1-self.join)
                d2z=dz*0
            f,g,h=[eins('ij,jk->ik',ch.chebvander(2*t-1,len(data)-j-1),ch.chebder(data,j,scl=2,axis=0))
                   for j in range(3)]
            out[0,ind]=f
            out[1,ind]=g/dz[:,None]
            out[2,ind]=(h-d2z[:,None]*out[1,ind])/dz[:,None]**2
        return out


if __name__=='__main__':
    sys.path.insert(0,str(HERE.parent/'qnm_alternate'))
    from filter_mode import report
    import time
    for tau,j,m,n in [(0,0,18,22),(0,0,24,32),(0,0,32,36),(.1,4,20,24),(.1,8,20,24),(.1,10,22,28)]:
        start=time.time()
        p=Bent(Background(tau,scale=4),m,n,tuple(range(0,j+1,2)))
        o,y=p.near(5.288-3.705j,k=1)
        mode=p.mode(o[0],y[:,0])
        print(tau,j,m,n,o[0],dict((k,float('%.2e'%v)) for k,v in report(mode,np.linspace(.26,.95,15)).items()),time.time()-start,flush=True)
        del p
