"""Comparison of non-Kerr vs. Kerr by counting zeros minus poles."""
from winding import make, partition, path, analyze, np
import csv
import sys

def ring(lev,n,j,low,high,steps=20,arc=6,scale=4.,fix=0.,degree=None):
    g=partition(lev,n)
    degrees=tuple(range(j%2,j+1,2))
    pts=path(low,high,steps=steps,arc=arc)
    for tau in (0.,.1,-.1,.25):
        p=make(tau,degrees,g,scale=scale,fix=fix,degree=degree if abs(tau)==.1 else None)
        y=np.array([p.logdet(z) for z in pts])
        if not tau:
            ref=y
            continue
        a=analyze(y-ref)
        yield dict(tau=tau,level=lev,n=n,J=j,low=low,high=high,steps=steps,arc=arc,scale=scale,fix=fix,
                   degree=p.p.bg.degree,**a)


if __name__=='__main__':
    j=int(sys.argv[1])
    n=9 if j<6 else 10
    kw={} if j<6 else dict(steps=16,arc=4,scale=3.6,fix=.5,degree=20)
    writer=None
    for lev,low,high in [(4,.1,10.),(6,.001,.1),(9,1.e-5,.001)]:
        for r in ring(lev,n,j,low,high,**kw):
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
                writer.writeheader()
            writer.writerow(r)
            sys.stdout.flush()
