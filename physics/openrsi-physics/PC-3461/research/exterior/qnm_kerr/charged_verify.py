"""Cross-check unstable Kerr roots and the predicted threshold accumulation."""
import csv
from pathlib import Path
import numpy as np
from charged_kerr import growing
from charged_shoot import refine
from charged_tower import asymptotics

HERE=Path(__file__).resolve().parent


def scan():
    for s,K in [(.6,2)]+[(1.4,j) for j in range(3,9)]:
        wh=2*K*np.sqrt(1+.5/s)
        w=min(growing(144,s,K),key=lambda z:z.real)
        k=w-wh
        assert -.2*wh<k.real<-.01 and k.imag>.0001
        def drift(N,angle):
            return min(abs(v-w) for v in growing(N,s,K,angle))
        a=drift(160,-.85)
        b=drift(192,0.)
        p,pe=refine(k,s,K,R=90.,angle=.6,tol=1.e-12)
        q,qe=refine(k,s,K,R=130.,angle=1.,join=1.4,outer=3.e5,tol=5.e-13)
        err=max(a,b,abs(k-p),abs(k-q),pe,qe)
        print(s,K,'w',w,'max drift/residual',err,flush=True)
        assert err<1.e-7 and p.imag>0 and q.imag>0
        yield dict(s=s,K=K,threshold=wh,Re=w.real,Im=w.imag,N160_bent=a,
                   N192_real=b,shoot1=abs(k-p),shoot2=abs(k-q),resid=max(pe,qe))


def tower():
    s,K=1.4,4
    val,q=asymptotics(s,K)
    for n in range(1,9):
        pred=val*q**n
        guess=pred if n>1 else -.2325+.01827j
        k,e=refine(guess,s,K,R=460.,tol=1.e-12)
        v,f=refine(guess,s,K,R=120.,angle=.7,join=1.25,outer=3.e5,tol=5.e-13)
        drift=abs(k-v)/abs(k)
        err=abs(k/pred-1)
        print('tower',n,k,'rel. drift',drift,'rel. leading estimate error',err,flush=True)
        assert max(drift,e,f)<1.e-7 and k.imag>0 and k.real<0
        if n>=3:
            assert err<.003
        if n==8:
            assert err<1.e-7
        yield dict(s=s,K=K,n=n,Re_k=k.real,Im_k=k.imag,rel_drift=drift,
                   wronskian=max(e,f),Re_pred=pred.real,Im_pred=pred.imag,
                   rel_asymptotic_error=err)


def save(name,rows):
    with (HERE/name).open('w') as f:
        out=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions.')
    save('charged_modes.csv',list(scan()))
    save('charged_tower.csv',list(tower()))
