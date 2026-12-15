"""Compare gauge-invariant Gram signals in the saved global modes."""
from modes import seeds
from sweep import read
from axis import np,HERE
import csv


def invariant(m,z,mu):
    g,d,_=m.bg.jet(z,mu,compact=False)
    h=m.jet(z,mu)[0]
    G=g[:,:,3:,3:]
    E=np.linalg.inv(np.linalg.cholesky(G))
    def components(X):
        Y=E@X[:,:,3:,3:]@E.swapaxes(-1,-2)
        return np.stack((Y[:,:,0,0],np.sqrt(2.)*Y[:,:,0,1],Y[:,:,1,1]),axis=-1)
    normal=np.cross(components(d[:,:,1]),components(d[:,:,2]))
    length=np.linalg.norm(normal,axis=-1)
    assert np.min(length)>1.e-8
    return np.einsum('ijk,ijk->ij',components(h),normal)/length


def compare():
    x,w=np.polynomial.legendre.leggauss(48)
    z=np.array([0.,1.e-4,1.e-3,.01,.1,.3,.5,.8])
    base=invariant(read(HERE/'axis_0.0.npz'),z,x)
    norm0=np.sqrt((abs(base)**2)@w)
    for tau in seeds:
        m=read(HERE/f'axis_{tau}.npz')
        h=invariant(m,z,x)
        norm=np.sqrt((abs(h)**2)@w)
        overlap=abs((base.conj()*h)@w)/(norm*norm0)
        for k,y in enumerate(z):
            yield dict(tau=tau,z=y,overlap=overlap[k],norm=norm[k],
                       relative=norm[k]/norm[0],Kerr_relative=norm0[k]/norm0[0])


if __name__=='__main__':
    with (HERE/'overlap.csv').open('w') as f:
        rows=list(compare())
        writer=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    for tau in seeds:
        out=[r for r in rows if r['tau']==tau]
        print(tau,'horizon',out[0]['overlap'],'lowest',min(r['overlap'] for r in out))
