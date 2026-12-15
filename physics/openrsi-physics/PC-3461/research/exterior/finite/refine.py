"""Refine previously computed solutions without changing the cut."""
from drive import Driven, HERE, sample
from diagnostics import rotation
import numpy as np
import sys


def load_solution(file):
    a=np.load(HERE/file)
    p=Driven(float(a['tau']),len(a['z'])-1,len(a['u']),float(a['z'][0]),
             (len(a['par'])-3)//5*2,int(a['N']),power=int(a['power']))
    y,c=a['y'],a['par']
    p.apply(y,c)
    return p,y,c


def refine(file,n,m,L,power,N=None,tau=None):
    w,y0,c0=load_solution(file)
    if tau is None: tau=w.tau
    p=Driven(tau,n,m,float(w.z[0]),L,N or w.N,power=power)
    c=np.zeros(5*(L//2)+3)
    k=min(len(c0),len(c))
    c[:k]=c0[:k]*(tau/w.tau)
    yi=sample(w.z,w.u,p.z,p.u,y0)[:,0,:].reshape(p.initial.shape)
    y=p.restart(yi*tau/w.tau)
    y,c=p.fit((y,c))
    return p,y,c


if __name__=='__main__':
    file,name=sys.argv[1:3]
    p,y,c=refine(file,*map(int,sys.argv[3:]))
    print(p.stats(y))
    print("q",rotation(p.s,c))
    p.save(name,y,c)
