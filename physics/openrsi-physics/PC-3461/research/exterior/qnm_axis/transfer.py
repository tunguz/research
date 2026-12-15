"""Assemble (A+sB)^(-1)B by local elimination and one interface solve."""
from axis import linalg,np
from scipy.linalg.blas import dgemm


def transfer(p,sigma):
    d=p.d
    # Build action of (A+sigma*B)^(-1)B in panel-interior and interface order.
    count=len(p.grid.inter)*d
    n=p.n*d
    wall=n-count
    W=np.zeros((count,count))
    X=np.zeros((n,n),order='F')
    T=np.zeros((count,n),order='F')
    blocks=[]
    current=0
    for slot,ix,A,B,U,L in p.parts:
        C=A+sigma*B
        m=len(ix)*d
        local=slice(current,current+m)
        F=linalg.lu_factor(C[:,:m],check_finite=False)
        Y=linalg.lu_solve(F,C[:,m:],check_finite=False)
        W[slot,slot]+=np.kron(L,np.eye(d))-np.einsum('ij,jkl->ikl',U,Y.reshape(len(ix),d,-1)).reshape(len(L)*d,-1)
        H=linalg.lu_solve(F,B,check_finite=False)
        T0=-np.einsum('ij,jkl->ikl',U,H.reshape(len(ix),d,-1)).reshape(len(L)*d,-1)
        ss=slice(wall+slot.start,wall+slot.stop)
        T[slot,local]+=T0[:,:m]
        T[slot,ss]+=T0[:,m:]
        X[local,local]=H[:,:m]
        X[local,ss]=H[:,m:]
        blocks.append((slot,local,Y))
        current+=m
    F=linalg.lu_factor(W,check_finite=False)
    X[wall:]=linalg.lu_solve(F,T,overwrite_b=True,check_finite=False)
    for slot,local,Y in blocks:
        X[local]-=dgemm(1.,Y,X[wall+slot.start:wall+slot.stop])
    return X


