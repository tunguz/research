from drive import Driven, HERE, end
import sys
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_legendre


def source(s,par,mu):
    # Unit-mean lapse / sqrt(b) clock in invariant latitude, remove mean rotation.
    a=end(mu,par)
    U=mu+2*(1-mu*mu)*a[:,6]
    b=np.exp(a[:,4])
    N=1/np.sqrt(b)
    Om=np.sqrt((1+2*s)/(2*s))
    V=a[:,8]*Om
    Q=(1+a[:,7])*Om+V*U/2
    return U,N,Q,V


def rotation(s,p):
    u,w=leggauss(100)
    U,N,Q,V = source(s,p,u)
    dU=source(s,p,u+1e-22j)[0].imag*1e22
    assert dU.min()>0
    return np.array([(2*l+1)*np.sum(w*dU*Q*eval_legendre(l,U))/np.sum(w*dU*N)
                     for l in [2,4,6,8,10,12]])


def report(p,y,par):
    z=np.exp(-p.depth*(.5+.5*np.cos(np.pi*(np.arange(p.n)+.5)/p.n)))
    err=p.check(y,z,np.linspace(0,.995,22))
    print('max, k',err.max((1,2)),err.max(2).argmax(1))
    print('radial',err[0].max(1))
    print('max each field',abs(y).max((0,1)))
    print('q',rotation(p.s,par))
    print(p.stats(y))


if __name__=='__main__':
    a=np.load(HERE/sys.argv[1])
    p=Driven(float(a['tau']),len(a['z'])-1,len(a['u']),a['z'][0],(len(a['par'])-3)//5*2,int(a['N']),power=int(a.get('power',1)))
    y,c=a['y'],a['par']
    p.apply(y,c)
    report(p,y,c)
