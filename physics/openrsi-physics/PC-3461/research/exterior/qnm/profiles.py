"""Compare real and deformed-contour eigenfunctions at identical (z,mu)."""
from growth import read, HERE, np, ck, csv, sys


def comparison(tau,K):
    a=read(HERE/'modes'/('grow'+('p' if tau>0 else 'm')+str(K)+'.npz'))
    b=read(HERE/'modes'/f'rot_{tau}_{K}.npz')
    assert a.bg.scale==b.bg.scale and a.bg.degree==b.bg.degree
    z=np.r_[0.,np.linspace(.241,.97,21)]
    x=np.polynomial.legendre.leggauss(37)[0]
    def mode(m):
        h=ck.unpack(m.jet(z,x),-1j*m.omega,K)[0]
        T=ck.stress(ck.unpack(m.bg.jet([1.],x,compact=True)),
                    ck.unpack(m.jet([1.],x,scaled=True),-1j*m.omega,K))
        return h,T[0],T[-1]
    h,t,g=mode(a)
    u,r,_=mode(b)
    J=ck.observer(np.linalg.inv(ck.unpack(a.bg.jet(z,x,compact=False))[0]))
    B=ck.observer(np.linalg.inv(g),True)
    def product(t,r):
        return np.einsum('nij,nij->',t.conj(),B@r@B)
    # Fix the one complex amplitude using only the boundary stress.
    amp=product(r,t)/product(r,r)
    def error(J,a,b):
        return max(ck.magnitude(J,a-amp*b))/max(ck.magnitude(J,a))
    return dict(tau=tau,K=K,stress=error(B,t,r),
                horizon=error(J[:len(x)],h[:len(x)],u[:len(x)]),
                outer=error(J[len(x):],h[len(x):],u[len(x):]))


if __name__=='__main__':
    writer=None
    for tau in [.1,-.1]:
        for K in range(3,9):
            r=comparison(tau,K)
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
                writer.writeheader()
            writer.writerow(r)
