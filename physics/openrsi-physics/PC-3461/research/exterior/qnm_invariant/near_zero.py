"""Replace the subtractive loss of x-s in the co-rotating Kerr metric."""
from winding import make, partition, path, analyze, np
from count import Multi, Blocks, Background
import csv, sys
from gnc import _pack,_mul,_constant,_coord,_inverse
from scipy.integrate import solve_ivp


class Regular(Background):
    def jet(self,z,mu,compact=False):
        # Same chart and scale as qnm_ingoing/gnc.py. Write
        # y=(1-z)*sqrt(x), f=y-(1-z)*sqrt(s), so that W=f*(2*y-f).
        z,mu=map(np.atleast_1d,(z,mu))
        assert z.dtype.kind=='f'
        s=1.4
        b=s*s*(1+2*s)
        root=np.sqrt(s)
        C,A=self.clock,self.scale
        # Integrate f/(1-z) after removing its AdS pole. Unlike f itself
        # this regular remainder has no apparent ODE singularity at z=1.
        def regular(t,u):
            y=A*t/C+(1-t)*(root+u)
            return (A/C)*b*(1-t)**2/(np.sqrt(1+b*((1-t)/y)**4)+1)/y**4
        sol=solve_ivp(regular,(0.,1.),[0.],method='DOP853',rtol=3.e-14,atol=1.e-16,dense_output=True)
        assert sol.success
        w=sol.sol(z)[0]
        wz=regular(z,w)
        r=1-z
        f=A*z/C+r*w
        fp=A/C+r*wz-w
        y=f+r*root
        fpp=-2*(A/C)*b*r**2*(f+r*fp)/(y**5*np.sqrt(1+b*(r/y)**4))
        F=np.stack([f,fp,fpp])
        R=-_coord(z)
        R[0]+=1
        W=_mul(F,F+2*root*R)
        R2=_mul(R,R)
        X=W+s*R2
        B=X+b*_mul(_mul(R2,R2),_inverse(X))
        BW=self.rotation*_mul(W,_constant(np.ones_like(z))+s*_mul(R2,_inverse(X)))
        G=C*C/(2*s)*_mul(_mul(W,W),_inverse(X))
        P=_coord(mu)
        I=_constant(np.ones_like(mu))
        Q=I-_mul(P,P)
        out=np.zeros((3,3,len(z),len(mu),5,5))
        for i,j,u,v in [(0,0,G,I),(0,1,_constant(A*np.ones_like(z)),I),
                        (0,3,BW,I),(0,4,BW,P/2),(2,2,X,_inverse(Q)/4),
                        (3,3,B,I),(3,4,B,P/2),(4,4,X,Q/4),(4,4,B,_mul(P,P)/4)]:
            out[...,i,j]+=np.einsum('au,bv->abuv',u,v)
            if i!=j:
                out[...,j,i]=out[...,i,j]
        return _pack(out,z,compact)


def run(j,n,level,lo,hi,scale=3.6):
    g=partition(level,n)
    degrees=tuple(range(j%2,j+1,2))
    zs=path(lo,hi,16,6)
    for tau in [0.,.1,-.1,.25]:
        if not tau:
            p=Blocks(Multi(Regular(0.,scale=scale),g,degrees,trace_fix=.5))
            ref=np.array([p.logdet(z) for z in zs])
        q=make(tau,degrees,g,scale=scale,fix=.5,degree=20 if abs(tau)==.1 else None)
        y=np.array([q.logdet(z) for z in zs])-ref
        yield dict(tau=tau,J=j,n=n,level=level,low=lo,high=hi,**analyze(y))


if __name__=='__main__':
    writer=None
    j=int(sys.argv[1])
    n=int(sys.argv[2])
    for level,l,h in [(10,1.e-6,1.e-5),(11,1.e-7,1.e-6),(13,1.e-8,1.e-7)]:
        for r in run(j,n,level,l,h):
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
                writer.writeheader()
            writer.writerow(r)
            sys.stdout.flush()
