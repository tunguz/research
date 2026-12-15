"""Radial subdomains with a frequency-dependent interface Schur solve."""
from contour import *



def lu(A):
    return linalg.lu_factor(np.asfortranarray(A),overwrite_a=True,check_finite=False)


def back(F,b):
    return linalg.lu_solve(F,b,check_finite=False)


class Grid:
    def __init__(self,points,counts):
        self.points,self.counts=np.array(points,complex),tuple(counts)
        self.sections=[]
        self.inter=[]
        self.D=[]
        self.inv=[]
        self.z=[]
        for k,(l,r,n) in enumerate(zip(points,points[1:],counts)):
            last=k==len(counts)-1
            if last:
                t,D,DD,iv=radial(n)
            else:
                t=np.sin(np.pi*np.arange(n)/(2*(n-1)))**2
                D,DD,iv=cheb(n,t)
            h=r-l
            z=l+h*t
            z[0]=l
            if not last:
                z[-1]=r
            self.D.append((D/h,DD/h**2))
            self.inv.append(iv)
            left=len(self.z)-(k>0)
            self.z.extend(z[int(k>0):])
            self.sections.append(slice(left,left+n))
            if not last:
                self.inter.append(left+n-1)
        self.z=np.array(self.z,complex)
        self.inter=np.array(self.inter)
        self.n=len(self.z)

    def segment(self,i,q):
        return self.points[i]+q*(self.points[i+1]-self.points[i])


def grid(order=14,angle=1.45,join=.24,reach=.07,split=.5,outer=None):
    return Grid([0.,reach*(1-1j*angle),join,split,.77,1.],
                [order,order+1,order,order,outer or order+2])


class Multi:
    def __init__(self,bg,grid,degrees,nq=None,trace_fix=0.):
        self.bg,self.grid,self.degrees=bg,grid,tuple(degrees)
        self.z,self.n=grid.z,grid.n
        self.nq=nq or max(12,2*max(degrees)+9)
        self.ops,self.labels=radial_blocks(bg,self.z,self.degrees,self.nq,trace_fix)
        self.d=len(self.labels)

    def local(self,k,omega):
        d=self.d
        g=self.grid
        part=g.sections[k]
        size=part.stop-part.start
        lo,hi=int(k>0),int(k<len(g.sections)-1)
        ix=np.arange(lo,size-hi)
        ib=np.r_[[0]*lo,[size-1]*hi].astype(int)
        G,J,K,T,V=[b[part][ix] for b in self.ops]
        D,DD=g.D[k]
        f=-1j*omega*self.bg.clock
        def assemble(idx):
            mat=(((G+f*T)[:,None,:,:]*np.eye(size)[np.ix_(ix,idx)][:,:,None,None])
                 + (J+f*V)[:,None,:,:]*D[np.ix_(ix,idx)][:,:,None,None]
                 + K[:,None,:,:]*DD[np.ix_(ix,idx)][:,:,None,None])
            return mat.transpose(0,2,1,3).reshape(len(ix)*d,len(idx)*d)
        factor=lu(assemble(ix))
        response=back(factor,assemble(ib))
        normal=D[ib].copy()
        if lo:
            normal[0]*=-1
        M=np.kron(normal[:,ib],np.eye(d))-eins('ij,jkl->ikl',normal[:,ix],response.reshape(len(ix),d,-1)).reshape(len(ib)*d,-1)
        ix=ix+part.start
        slot=slice((k-lo)*d,(k+hi)*d)
        return M,(slot,ix,factor,response,normal[:,np.arange(lo,size-hi)])

    def near(self,target,k=2,tol=2e-10):
        d=self.d
        g=self.grid
        factors=[]
        schur=np.zeros((d*len(g.inter),)*2,complex)
        for j in range(len(g.sections)):
            s,info=self.local(j,target)
            schur[info[0],info[0]]+=s
            factors.append(info)
        F=lu(schur)
        T,V=self.ops[3:]
        def apply(x):
            x=x.reshape(self.n,d)
            R=eins('nij,nj->ni',T,x)
            for (D,_),part in zip(g.D,g.sections):
                R[part]+=eins('nij,nj->ni',V[part],eins('ij,jk->ik',D,x[part]))
            R*=1j*self.bg.clock
            wall=np.zeros(len(schur),complex)
            for slot,ix,factor,response,normal in factors:
                R[ix]=back(factor,R[ix].ravel()).reshape(-1,d)
                wall[slot]-=eins('ij,jk->ik',normal,R[ix]).ravel()
            u=back(F,wall)
            R[g.inter]=u.reshape(-1,d)
            for slot,ix,_,response,normal in factors:
                R[ix]-=eins('ij,j->i',response,u[slot]).reshape(-1,d)
            return R.ravel()
        m=d*self.n
        v=np.random.default_rng(211).standard_normal(m)
        vals,Y=eigs(LinearOperator((m,m),matvec=apply,dtype=complex),k=k,
                    ncv=max(10,2*k+2),v0=v,tol=tol)
        return target+1/vals,Y

    def mode(self,om,vector):
        return Piecewise(self.bg,self.grid,self.degrees,om,vector)


class Piecewise(Mode):
    def __init__(self,bg,grid,degrees,om,v):
        self.grid=grid
        self.values=v.reshape(grid.n,-1).copy()
        self.values/=self.values.flat[abs(self.values).argmax()]
        blocks=[eins('ij,jk->ik',M,self.values[part]) for M,part in zip(grid.inv,grid.sections)]
        self.bg,self.degrees,self.om,self.omega=bg,tuple(degrees),om,bg.clock*om
        self.c=blocks

    def radial_jet(self,z):
        out=np.zeros((3,len(z),self.c[0].shape[1]),complex)
        bins=np.searchsorted(self.grid.points[1:-1].real,z.real,side='right')
        for q in np.unique(bins):
            use=bins==q
            c=self.c[q]
            l,r=self.grid.points[q:q+2]
            t=2*(z[use]-l)/(r-l)-1
            if np.max(abs(t.imag))>1e-6:
                raise ValueError('Off contour. Use real z on the exterior panel or sample the inner complex segments.')
            for j in range(3):
                out[j,use]=eins('ij,jk->ik',ch.chebvander(t,len(c)-j-1),
                                ch.chebder(c,j,scl=2/(r-l),axis=0))
        return out


if __name__=='__main__':
    import time
    sys.path.insert(0,str(HERE.parent/'qnm_alternate'))
    from filter_mode import report
    for tau,j,n in [(0,0,12),(0,0,16),(0,0,22),(.1,8,14),(.1,12,16)]:
        s=time.time()
        p=Multi(Background(tau,scale=4),grid(n),range(0,j+1,2))
        t=time.time()
        o,y=p.near(5.288-3.705j,k=1)
        m=p.mode(o[0],y[:,0])
        print(tau,j,n,o[0],{k:float('%.2g'%v) for k,v in report(m,np.linspace(.24,.984,18)).items()},
              round(t-s,3),round(time.time()-t,3),[float('%.2g'%np.max(abs(x[-2:]))) for x in m.c])
