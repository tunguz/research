"""Absolute Kerr reference counts by direct dense spectrum per harmonic."""
from winding import make, partition, path, np
import csv,sys


def kerr(lev,n,j,low,high,scale,fix):
    g=partition(lev,n)
    # Restrict the reference to one harmonic at a time.
    p=make(0.,(j,),g,scale=scale,fix=fix)
    shift=np.sqrt(low*high)
    v=p.spectrum(shift,qz=(j<2 and lev>=6))
    w=(v.real>0)&(abs(v)>low)&(abs(v)<high)
    poles=v[w]
    # Independent pointwise normalization check of determinant vs. product
    # over poles on the same finite annulus.
    z=path(low,high,steps=8,arc=2)
    d=np.array([p.logdet(s) for s in z])
    t=np.log(z[:,None]-v[None,:]).sum(axis=1)
    err=np.max(abs(np.expm1((d-d[0])-(t-t[0]))))
    right=v[v.real>0]
    return dict(n=n,level=lev,j=j,lo=low,hi=high,scale=scale,fix=fix,
                count=len(poles),sigma=max(poles.real,default=0.),
                largest_below=max(abs(right[abs(right)<=low]),default=0.),
                smallest_above=min(abs(right[abs(right)>=high]),default=np.inf),
                norm_error=err)


if __name__=='__main__':
    n=int(sys.argv[1])
    writer=None
    for level,lo,hi in [(4,.1,10.),(6,.001,.1),(9,1.e-5,.001)]:
        for j in range(6 if n==9 else 8):
            r=kerr(level,n,j,lo,hi,4. if n==9 else 3.6,0. if n==9 else .5)
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
                writer.writeheader()
            writer.writerow(r)
            sys.stdout.flush()
