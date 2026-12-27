"""Untrusted proposals only. The proof checks the rounded vectors afresh."""
from pathlib import Path
import argparse,time
import numpy as np
from scipy.linalg.lapack import dgetrf,dgetri,dgetri_lwork
from matrix import DEN,check

def propose(folder):
    begin=time.monotonic()
    a=np.load(folder/'block.npy',mmap_mode='r')
    n=len(a)
    check(n<40000,'proposal dimension')
    f=np.array(a[:,:n].T,dtype=float,order='F')
    f*=1/DEN
    print(folder,n,'ready',time.monotonic()-begin,flush=True)
    f,p,i=dgetrf(f,overwrite_a=1)
    check(i==0,('factor',i))
    print('factored',time.monotonic()-begin,flush=True)
    work,i=dgetri_lwork(n)
    check(i==0,'workspace')
    X,i=dgetri(f,p,lwork=int(work),overwrite_lu=1)
    check(i==0,('inverse',i))
    print('inverted',time.monotonic()-begin,flush=True)
    out=np.lib.format.open_memmap(folder/'proposal.npy',mode='w+',dtype=np.int32,shape=(n,n))
    powers=[]
    for a in range(0,n,256):
        u=X.T[a:a+256]
        mass=np.abs(u).sum(axis=1)
        check(np.all(np.isfinite(mass)) and np.all(mass>0),'proposal finite')
        pw=np.clip(30-np.ceil(np.log2(mass)),16,34).astype(int)
        q=np.rint(u*np.exp2(pw[:,None]))
        check(np.max(np.abs(q).sum(axis=1))<(1<<31),'integer proposal')
        out[a:a+256]=q.astype(np.int32)
        powers+=pw.tolist()
    np.save(folder/'p.npy',np.asarray(powers,dtype=np.int32))
    out.flush()
    print('stored',min(powers),max(powers),time.monotonic()-begin,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('folder',type=Path)
    propose(ap.parse_args().folder)
