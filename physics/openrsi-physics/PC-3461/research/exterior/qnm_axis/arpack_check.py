"""Direct complex Arnoldi solve as a separate radial/eigenvector check."""
from axis import Axis,Grid,HERE,np
from modes import seeds
import csv
from sweep import inspect,read
from filter_mode import report,unpack,stress,magnitude,observer


def compare(a,b):
    # Same coordinate scale, common phase and normalization fixed at infinity.
    assert a.bg.scale==b.bg.scale
    x=np.polynomial.legendre.leggauss(31)[0]
    def response(m):
        g=unpack(m.bg.jet([1.],x,compact=True))
        H=unpack(m.jet([1.],x,scaled=True),-1j*m.omega)
        T,_,_,_,G=stress(g,H)
        return T,observer(np.linalg.inv(G),True)
    t,U=response(a)
    u,_=response(b)
    def prod(t,u):
        return np.einsum('nij,nij->',t.conj(),U@u@U)
    amp=prod(u,t)/prod(u,u)
    def ratio(J,h,k):
        return max(magnitude(J,h-amp*k))/max(magnitude(J,h))
    def sample(z):
        h=unpack(a.jet(z,x))[0]
        k=unpack(b.jet(z,x))[0]
        J=observer(np.linalg.inv(unpack(a.bg.jet(z,x))[0]))
        return ratio(J,h,k)
    return dict(stress_difference=ratio(U,t,u),horizon_difference=sample([0.]),
                inner_difference=sample(np.geomspace(1.e-5,.1,17)),
                outer_difference=sample(np.linspace(.1,.98,20)))


def check(tau):
    z=[0.,.000125,.00038,.001,.0026,.0067,.0175,.045,.113,.265,.49,.71,.87,1.]
    g=Grid(z,[19]+[17]*11+[21])
    degrees=(2,) if tau==0 else range(0,13,2)
    p=Axis(tau,17,degrees,scale=4.,trace_fix=.5,mesh=g,
           degree=20 if abs(tau)==.1 else None)
    p.balance(15.)
    o,y=p.near(1j*(seeds[tau]+1.5e-6),k=1,tol=5.e-11)
    m=p.mode(o[0],y[:,0].reshape(p.n,-1)/p.factor)
    ref=read(HERE/f'axis_{tau}.npz')
    r=report(m,np.linspace(.08,.98,19),np.polynomial.legendre.leggauss(37)[0])
    return dict(tau=tau,sigma=m.om.imag,re=m.om.real,difference=abs(m.om-ref.om),
                **inspect(m),Eext=r['ein'],ward37=r['ward'],**compare(ref,m))


if __name__=='__main__':
    with (HERE/'arpack_check.csv').open('w') as f:
        writer=None
        for tau in seeds:
            row=check(tau)
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=row,lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            f.flush()
            print(row,flush=True)
