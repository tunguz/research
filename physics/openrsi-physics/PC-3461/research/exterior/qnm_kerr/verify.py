"""Reproduce the two Kerr controls using EF collocation and static flux matching."""
from pathlib import Path
import csv
import numpy as np
from scipy import linalg
from squashing import modes, pencil
from flux import refine

HERE=Path(__file__).resolve().parent


def slope(s,omega,N=60,k=1.8,h=1.e-5):
    """Left/right generalized-eigenspace derivative with centered s derivative."""
    z,L,R=pencil(N,s,k)
    w,U,V=linalg.eig(L,R,left=True,right=True)
    j=np.argmin(abs(w-omega))
    _,Lp,Rp=pencil(N,s+h,k)
    _,Lm,Rm=pencil(N,s-h,k)
    A=(Lp-Lm-w[j]*(Rp-Rm))/(2*h)
    p=lambda m:np.einsum('i,ij,j->',U[:,j].conj(),m,V[:,j])
    return p(A)/p(R)


def scan(s):
    base=modes(64,s,k=1.8)
    tests=[modes(n,s,k) for n,k in [(48,1.5),(64,2.2),(80,1.8),(80,2.2)]]
    rows=[]
    for j,w in enumerate(base[:4]):
        closest=lambda S:min(S,key=lambda v:abs(v-w))
        drift=[abs(closest(q)-w) for q in tests]
        root,err=refine(w,s=s,k=2.,left=.005,right=.001,tol=2e-12)
        other,res=refine(w,s=s,k=2.35,left=.003,right=.0007,tol=8e-13,join=.34)
        dw=slope(s,w)
        delta=abs(dw-slope(s,w,N=64,k=2.2,h=3.e-5))
        assert min(np.diff([0]+[abs(v) for v in base[:4]]))>1
        assert max(drift[1:])<1.e-6
        assert max(abs(root-w),abs(other-w))<1.e-6
        assert max(err,res)<1.e-7
        assert delta<5.e-5
        ray=dw*1134/(3575*105) if s==1.4 else 0j
        print('s',s,'index',j,'omega',w,'max difference',max(drift[1:]+[abs(root-w),abs(other-w)]),
              'domega/dtau',ray,flush=True)
        rows.append(dict(s=s,index=j,Re=w.real,Im=w.imag,N48=drift[0],
                         N64_alt=drift[1],N80=drift[2],N80_alt=drift[3],
                         flux1=abs(root-w),flux2=abs(other-w),flux_resid=max(err,res),
                         Re_ds=dw.real,Im_ds=dw.imag,slope_change=delta,
                         Re_dtau=ray.real,Im_dtau=ray.imag))
    return rows


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions.')
    rows=scan(.6)+scan(1.4)
    with (HERE/'frequencies.csv').open('w') as f:
        out=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
