"""Untrusted inverse search. Its only output is a file of integer witnesses."""
from pathlib import Path
import sys
from time import monotonic
import numpy as np
from scipy.linalg.lapack import dgetrf, dgetri, dgetri_lwork

from construct import CONFIG, need


def propose(name,folder):
    start=monotonic()
    _,_,_,n,h = CONFIG[name]
    a = np.memmap(folder/'operator.i64',dtype='<i8',mode='r',shape=(n,h))
    low = np.empty((n,n),order='F')
    np.multiply(a[:,:n].T,2.**-50,out=low)
    del a
    print(name,'low square',monotonic()-start,flush=True)
    work,status = dgetri_lwork(n)
    need(status==0,'workspace')
    lu,piv,status = dgetrf(low,overwrite_a=True)
    need(status==0,'LU')
    del low
    print(name,'factored',monotonic()-start,flush=True)
    v,status = dgetri(lu,piv,lwork=int(work),overwrite_lu=True)
    need(status==0,'inverse')
    del lu
    print(name,'proposed',monotonic()-start,flush=True)
    with (folder/'candidate.i32').open('xb') as dest:
        for i in range(0,n,128):
            x = v.T[i:i+128]
            norms = np.sum(np.abs(x),axis=1)
            need(np.all(np.isfinite(norms)&(norms>0)),'proposal')
            p = np.floor(np.log2(((1<<31)-n)/norms)).astype(int)
            need(np.all((12<=p)&(p<=42)),'exponent')
            q = np.rint(np.ldexp(x,p[:,None]))
            need(np.all(np.abs(q)<1<<31),'candidate words')
            np.column_stack((p,q)).astype('<i4').tofile(dest)
    print(name,'ready',monotonic()-start,flush=True)


if __name__=='__main__':
    propose(sys.argv[1],Path(sys.argv[2]))
