"""Gravitational modes with angular dependence exp(2 i K psi), K >= 2."""
from panels import *
from scipy.special import eval_jacobi, gammaln
from functools import partial


def helicity(x,degrees,weights=None,K=2):
    q=1-x*x
    # Unit circular polarizations in the (dmu/sqrt(q),sqrt(q) dphi) plane.
    E=np.zeros((len(x),5,5),complex)
    E[:,0,0]=E[:,1,3]=E[:,2,1]=1.
    E[:,2,2]=x*.5
    E[:,3:,4]=1/np.sqrt(2*q)[:,None]
    E[:,3,2]=1j*np.sqrt(q/2)
    E[:,4,2]=-E[:,3,2]
    spin=[0,0,0,1,-1]
    # Terms (coordinate, constant, mu power, twice q power).
    parts=[[(0,1,0,0)],[(3,1,0,0)],[(1,1,0,0),(2,.5,1,0)],
           [(4,1/sq,0,-1),(2,1j/sq,0,1)],[(4,1/sq,0,-1),(2,-1j/sq,0,1)]]
    labels=[]
    cols=[]
    for j in degrees:
        for l,t in zip(a,b):
            s=spin[l]+spin[t]
            u=abs(K-s)
            n=j-u
            if n<0: continue
            norm=np.exp(.5*((2*u+1)*np.log(2)-np.log(2*j+1)+2*gammaln(j+1)
                            -gammaln(n+1)-gammaln(n+2*u+1)))
            p=eval_jacobi(n,u,u,x)/norm
            dp=eval_jacobi(n-1,u+1,u+1,x)*(n+2*u+1)/(2*norm) if n else 0.
            ddp=eval_jacobi(n-2,u+2,u+2,x)*(n+2*u+1)*(n+2*u+2)/(4*norm) if n>1 else 0.
            H=np.zeros((3,len(x),5,5),complex)
            for i,c,v,m in parts[l]:
                for k,d,w,h in parts[t]:
                    r=(u+m+h)/2
                    f=q**r
                    df=-2*r*x*q**(r-1)
                    ddf=4*r*(r-1)*x*x*q**(r-2)-2*r*q**(r-1)
                    X,Y,Z=f*p,df*p+f*dp,ddf*p+2*df*dp+f*ddp
                    for _ in range(v+w):
                        X,Y,Z=x*X,X+x*Y,2*Y+x*Z
                    H[:,:,i,k]+=c*d*np.array([X,Y,Z])
            H=(H+H.swapaxes(-1,-2))/(2 if l==t else sq)
            cols.append(H[:,:,a,b])
            labels.append((j,s,(l,t)))
    Y=np.stack(cols,axis=-1)
    if weights is None: return Y
    ei=np.linalg.inv(E)
    I=eins('nij,nkj->nik',ei,ei.conj()).real
    U=eins('nij,njkd->nikd',I,Y[0][:,unpack].conj())
    U=eins('nikd,nkj->nijd',U,I)
    proj=U[:,a,b]*(1+(a!=b))[None,:,None]*weights[:,None,None]
    assert np.max(abs(eins('nai,naj->ij',proj,Y[0])-np.eye(len(cols))))<1.e-8
    return Y,proj,labels


class Rotating(Multi):
    """near takes and returns T-frequency. Internal shift uses the horizon frame."""
    def __init__(self,bg,grid,K,degrees,nq=None,trace_fix=0.):
        self.bg,self.grid,self.degrees,self.K=bg,grid,tuple(degrees),K
        self.z,self.n=grid.z,grid.n
        self.nq=nq or max(20,2*max(degrees)+9)
        self.angular=partial(helicity,K=K)
        self.ops,self.labels=radial_blocks(bg,self.z,self.degrees,self.nq,trace_fix,K,self.angular)
        self.d=len(self.labels)
        self.offset=2*K*bg.rotation/bg.clock

    def near(self,target,**kw):
        o,y=super().near(target-self.offset,**kw)
        return o+self.offset,y

    def mode(self,om,vector):
        return Rotation(self.bg,self.grid,self.degrees,om,vector,self.K)


class Rotation(Piecewise):
    def __init__(self,bg,grid,degrees,om,vector,K):
        super().__init__(bg,grid,degrees,om,vector)
        self.K=K
        self.omega=bg.clock*om-2*K*bg.rotation
        self.angular=partial(helicity,K=K)

    def jet(self,z,mu,scaled=False):
        g,d,dd=super().jet(z,mu,scaled)
        d[:,:,3]=2j*self.K*g
        dd[:,:,3]=dd[:,:,:,3]=2j*self.K*d
        return g,d,dd


def predict(bg,K,n=60):
    # Diagnostic unbent Kerr spectrum in a one-polarization sector.
    z,D,DD,inv=radial(n)
    ops,_=radial_blocks(bg,z,(K-2,),max(16,K+5),0.,K,partial(helicity,K=K))
    G,J,U,T,V=[o[:,:,0] for o in ops]
    return linalg.eigvals(G*np.eye(n)+J*D+U*DD,1j*bg.clock*(T*np.eye(n)+V*D))+2*K*bg.rotation/bg.clock


if __name__=='__main__':
    bg=Background(0)
    for K in (2,3,4,5,6,7,8,9,10,12,14,16,20):
        f=predict(bg,K,90)
        ok=(f.real>2*K-1)&(f.real<2*K+6)&(f.imag>-.8)
        print(K,round(2*K*bg.rotation/bg.clock,3),f[ok][:8])
