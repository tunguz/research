"""Short-time Lorenz-gauge gravitational wave on the numerical outer metric.

Restrict to compactly supported U(1)^2-invariant data before any signal
can reach the ends. No falloff assumption about outgoing radiation is used.
"""
import sys
from time import time
import numpy as np
from scipy.special import expit
from scipy import fft
from packet import packet, BOX, HERE, sample, metric, mesh, install

eins=np.einsum
a,b=np.triu_indices(5)
unpack=np.zeros((5,5),int)
unpack[a,b]=unpack[b,a]=np.arange(len(a))


def geom_jets(data,z,x):
    fields=sample(data['z'],data['u'],z,x,data['y'])
    G,h,_=metric(float(data['s']),*mesh(z,x),fields)
    g=np.zeros((len(fields),5,5))
    d=np.zeros((len(fields),5,5,5))
    dd=np.zeros((len(fields),5,5,5,5))
    g[:,:3,:3],g[:,3:,3:]=G[0],h[0]
    d[:,3:,:3,:3],d[:,3:,3:,3:]=G[1],h[1]
    dd[:,3:,3:,:3,:3],dd[:,3:,3:,3:,3:]=G[2],h[2]
    return g,d,dd


def connection(g,d,dd):
    def low(q):
        return (np.swapaxes(q,-3,-2)+np.moveaxis(q,-3,-1)-q)*.5
    I=np.linalg.inv(g)
    A=eins('nia,najk->nijk',I,low(d))
    B=eins('nia,nxajk->nxijk',I,low(dd)-eins('nxab,nbjk->nxajk',d,A))
    return I,A,B


def ricci(g,d,dd):
    I,A,B=connection(g,d,dd)
    return (4*g+eins('naaij->nij',B)-eins('njaia->nij',B)
            +eins('naab,nbij->nij',A,A)-eins('najb,nbia->nij',A,A))


def blocks(g,d,dd,check=True,hopf=False):
    I,A,B=connection(g,d,dd)
    T=eins('ncd,nkcd->nk',I,A)
    # R^e_{a d b}, then R^e_a^f_b
    r=eins('nedk,nkba->neadb',A,A)+B.transpose(0,2,4,1,3)
    r-=r.swapaxes(3,4).copy()
    if check:
        assert abs(eins('neaeb->nab',r)+4*g).max()<1e-6
    # Zero-order part of the tensor wave equation.
    V=2*(eins('neadb,ndf->nabef',r,I)
         +eins('neca,nfcb->nabef',eins('ncd,neda->neca',I,A),A))
    U=(-eins('ncd,nceda->nea',I,B)
       +eins('ndka,nedk->nea',eins('ncd,nkca->ndka',I,A),A)
       +eins('nd,neda->nea',T,A))
    derivatives=[None,0,3,4]+([1] if hopf else [])
    C=np.zeros((len(g),len(derivatives),15,15),dtype=g.dtype)
    for k,q in enumerate(derivatives):
        R=U if k==0 else -2*eins('nc,neca->nea',I[:,q,:],A)
        D=eins('nea,bf->nabef',R,np.eye(5))
        D+=D.transpose(0,2,1,4,3).copy()
        if k==0:
            D+=V
        D=D[:,a,b]
        C[:,k]=D[:,:,a,b]+D[:,:,b,a]*(a!=b)
        if k:
            C[:,k]-=T[:,q,None,None]*np.eye(15)
    return C,I,A


def maxabs(q):
    return float(abs(q).max())


class Pulse:
    def __init__(self,data,n):
        install()
        z,x,v,meta=packet(data,n)
        self.meta=meta
        self.z,self.x=z,x
        self.n=n
        self.zero=np.zeros((n*n,15))
        self.vel=v[:,a,b]
        self.data=data
        mats=[]
        for i in range(0,n,4):
            mats.append(blocks(*geom_jets(data,z[i:i+4],x)))
        self.C,self.I,self.A=(np.concatenate(part) for part in zip(*mats))
        self.factor=-1/self.I[:,0,0,None]
        k=np.pi*fft.fftfreq(n,1/n)
        l=k.copy()
        if n%2==0: l[n//2]=0.
        u,w=k[:,None,None]/BOX[0],k[None,:,None]/BOX[1]
        du,dw=l[:,None,None]/BOX[0],l[None,:,None]/BOX[1]
        self.weights=[1j*du,1j*dw,-u*u,-du*dw,-w*w]
        self.spatial=np.stack([self.I[:,3,3],2*self.I[:,3,4],self.I[:,4,4]],1)
        self.speeds=np.sqrt(self.factor*self.spatial[:,[0,2]]).max(0)
        self.margin=BOX*(1-np.array([meta['support_u'],meta['support_mu']]))-2*BOX/n
        self.safe=np.min(self.margin/self.speeds)

    def deriv(self,h,order=5):
        F=fft.fft2(h.reshape(self.n,self.n,15),axes=(0,1))
        return [fft.ifft2(w*F,axes=(0,1)).real.reshape(-1,15)
                for w in self.weights[:order]]

    def acceleration(self,h,v):
        u,x,uu,ux,xx=self.deriv(h)
        dr=np.stack((h,v,u,x),axis=1)
        acc=eins('nkij,nkj->ni',self.C,dr)
        for i,A in enumerate([uu,ux,xx]):
            acc+=self.spatial[:,i,None]*A
        return self.factor*acc

    def run(self,tend,nt):
        assert 0<tend<self.safe
        h,v=self.zero.copy(),self.vel.copy()
        dt=tend/nt
        for i in range(nt):
            g1=v
            k1=self.acceleration(h,g1)
            g2=v+dt/2*k1
            k2=self.acceleration(h+dt/2*g1,g2)
            g3=v+dt/2*k2
            k3=self.acceleration(h+dt/2*g2,g3)
            g4=v+dt*k3
            k4=self.acceleration(h+dt*g3,g4)
            h=h+dt/6*(g1+2*(g2+g3)+g4)
            v=v+dt/6*(k1+2*(k2+k3)+k4)
        return h,v

    def inspect(self,h,v):
        n=self.n
        u,x,uu,ux,xx=self.deriv(h)
        vu,vx=self.deriv(v,2)
        vv=self.acceleration(h,v)
        q=h[:,unpack]
        dq=np.zeros_like(self.A)
        dq[:,0],dq[:,3],dq[:,4]=v[:,unpack],u[:,unpack],x[:,unpack]
        d=eins('neca,neb->ncab',self.A,q)
        D=dq-d-d.swapaxes(2,3)
        div=eins('nca,ncab->nb',self.I,D)
        trace=eins('nab,nab->n',self.I,q)
        # Compare the unreduced, ungauged equations by complex step,
        # in disjoint slabs to keep peak memory small.
        residual,rate,scalar=0.,0.,[]
        for i in range(0,n,4):
            s=slice(i*n,(i+4)*n)
            g,dg,ddg=geom_jets(self.data,self.z[i:i+4],self.x)
            ddq=np.zeros_like(ddg)
            for r,t,w in [(0,0,vv),(0,3,vu),(0,4,vx),(3,3,uu),(3,4,ux),(4,4,xx)]:
                ddq[:,r,t]=ddq[:,t,r]=w[s][:,unpack]
            step=1.e-21
            E=ricci(g+1j*step*q[s],dg+1j*step*dq[s],ddg+1j*step*ddq).imag/step
            residual=max(residual,maxabs(E))
            rate=max(rate,maxabs(ddq))
            # Delta g_phi phi at fixed g_psi psi and g_psi phi.
            labels=dg[:,3:,1,1:3].swapaxes(1,2)
            shift=np.linalg.solve(labels,q[s,1,1:3,None])[...,0]
            scalar.extend(q[s,2,2]-eins('na,na->n',dg[:,3:,2,2],shift))
        scalar=np.array(scalar).reshape(n,n)
        edge=max(maxabs(h.reshape(n,n,-1)[[0,-1]]),maxabs(h.reshape(n,n,-1)[:,[0,-1]]))
        return dict(trace=maxabs(trace),div=maxabs(div),ein=residual,
                    rel=residual/rate,amplitude=maxabs(h),edge=edge,
                    observable=maxabs(scalar),center=scalar[n//2,n//2]),scalar


if __name__=='__main__':
    st=time()
    data=np.load(HERE/sys.argv[1])
    n=int(sys.argv[2])
    P=Pulse(data,n)
    print('steps',n,'Tguard',P.safe,'speeds',P.speeds,'setup',time()-st)
    h,v=P.run(.016,n//3)
    print(P.inspect(h,v)[0],time()-st)
